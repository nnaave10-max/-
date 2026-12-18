// V61 — persistent tournament scheduler. No database schema change.
const {randomUUID,randomInt}=require('crypto');
function shuffle(items){let a=[...items];for(let i=a.length-1;i>0;i--){let j=randomInt(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
function awards(n){return n>=12?[4,3,2,1]:n>=8?[3,2,1]:n>=5?[2,1]:[1];}
function isNew(t){return t.current?.version===61;}
function live(t){return t.status==='active'?(isNew(t)?t.current.matches.filter(m=>!m.winner):t.current?[t.current]:[]):[];}
function init(t){
  t.mode=t.mode==='black'?'black':'knockout';
  t.status='active';t.out=[];t.ranking=[];t.pairs=[];
  t.players=shuffle(t.players);t.players.forEach((p,i)=>p.seed=i);
  t.current={version:61,matches:[],rounds:[]};
  if(t.mode==='knockout'){
    for(let n=t.players.length;n>1;n=Math.ceil(n/2))t.current.rounds.push({size:n,entrants:[],bye:null});
    t.current.rounds[0].entrants=t.players.map(p=>p.id);
  }
  schedule(t);
}
function add(t,a,b,round,kind='main'){
  const m={id:randomUUID(),a,b,round,kind,winner:null,points:null};
  t.current.matches.push(m);return m;
}
function finish(t,ranking){t.ranking=ranking;t.status='done';t.finished_at=new Date().toISOString();}
function schedule(t){
  if(t.status!=='active')return;
  let c=t.current;
  if(t.mode==='black'){
    const alive=t.players.filter(p=>!t.out.includes(p.id));
    if(alive.length===1){finish(t,[alive[0].id,...t.out.slice().reverse()]);return;}
    const busy=new Set(live(t).flatMap(m=>[m.a,m.b]));
    const free=shuffle(alive.filter(p=>!busy.has(p.id)).map(p=>p.id));
    while(free.length>=2)add(t,free.pop(),free.pop(),null);
    return;
  }
  for(let i=0;i<c.rounds.length;i++){
    let r=c.rounds[i],used=new Set(c.matches.filter(m=>m.kind==='main'&&m.round===i).flatMap(m=>[m.a,m.b]));
    if(r.bye)used.add(r.bye);
    let available=shuffle(r.entrants.filter(id=>!used.has(id)));
    while(available.length>=2)add(t,available.pop(),available.pop(),i);
    if(available.length===1&&r.entrants.length===r.size&&r.size%2===1&&!r.bye){
      r.bye=available[0];c.rounds[i+1].entrants.push(r.bye);
    }
  }
  const last=c.rounds.length-1;
  // Semifinal losers can contest bronze, while the final runs independently.
  let semis=c.matches.filter(m=>m.kind==='main'&&m.round===last-1);
  if(t.players.length>=8&&semis.length===2&&semis.every(m=>m.winner)&&!c.matches.some(m=>m.kind==='bronze')){
    add(t,...semis.map(m=>m.a===m.winner?m.b:m.a),last,'bronze');
  }
  // With three semifinal entrants there is one semifinal loser. When four
  // places score, run a separate fourth-place knockout among the prior losers.
  if(t.players.length>=12&&c.rounds[last-1]?.size===3&&!c.placement){
    let prior=c.matches.filter(m=>m.kind==='main'&&m.round===last-2);
    if(prior.length&&prior.every(m=>m.winner)&&prior.length===Math.floor(c.rounds[last-2].size/2)){
      c.placement={pool:shuffle(prior.map(m=>m.a===m.winner?m.b:m.a)),winner:null};
    }
  }
  if(c.placement&&!c.placement.winner&&!c.matches.some(m=>m.kind==='fourth'&&!m.winner)){
    let pool=c.placement.pool;
    if(pool.length===1)c.placement.winner=pool[0];
    else if(pool.length>=2)add(t,pool.pop(),pool.pop(),last,'fourth');
  }
  const final=c.matches.find(m=>m.kind==='main'&&m.round===last);
  const bronze=c.matches.find(m=>m.kind==='bronze');
  if(!final?.winner||live(t).length||(c.placement&&!c.placement.winner))return;
  const loser=m=>m.a===m.winner?m.b:m.a;
  let ranked=[final.winner,loser(final)];
  if(bronze?.winner)ranked.push(bronze.winner,loser(bronze));
  else ranked.push(...semis.filter(m=>m.winner).sort((a,b)=>a.points-b.points).map(loser));
  if(c.placement?.winner)ranked.push(c.placement.winner);
  let rest=c.matches.filter(m=>m.kind==='main'&&m.winner).sort((a,b)=>b.round-a.round||a.points-b.points||t.players.find(p=>p.id===loser(a)).seed-t.players.find(p=>p.id===loser(b)).seed).map(loser);
  finish(t,[...new Set([...ranked,...rest])]);
}
function result(t,id,winner,points){
  if(t.status!=='active'||![1,2,3].includes(points))return false;
  let m=t.current.matches.find(m=>m.id===id);
  if(!m||m.winner||![m.a,m.b].includes(winner))return false;
  let loser=m.a===winner?m.b:m.a,w=t.players.find(p=>p.id===winner),l=t.players.find(p=>p.id===loser);
  m.winner=winner;m.points=points;w.score+=points;l.loss+=points;w.played++;l.played++;w.wins++;w.last=l.last=Date.now();
  if(t.mode==='black'){if(l.loss>=t.target)t.out.push(loser);}
  else if(m.kind==='main'){
    t.out.push(loser);
    if(m.round+1<t.current.rounds.length)t.current.rounds[m.round+1].entrants.push(winner);
  }else if(m.kind==='fourth'){t.current.placement.pool.push(winner);}
  schedule(t);return true;
}
module.exports={init,schedule,result,isNew,live,awards};
