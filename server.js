const TE=require('./tournament-engine');
const express=require('express'),http=require('http'),crypto=require('crypto');const app=express(),server=http.createServer(app),io=require('socket.io')(server);app.use(express.static(__dirname+'/public'));const rooms=new Map(),rematchRequests=new Map();
function rollDie(){return crypto.randomInt(1,7);}
function fresh(config={}){let b=Array(24).fill(0);for(const [i,n] of [[23,2],[12,5],[7,3],[5,5],[0,-2],[11,-5],[16,-3],[18,-5]])b[i]=n;return {strict:config.strict===true,clock:makeClock(config),b,bar:[0,0],off:[0,0],turn:null,opening:[null,null],dice:[],rolled:false,winner:null,history:[],faces:[],event:null,seq:0};}
function makeClock(c){let turn=[15,30,45,60,120].includes(c.turn)?c.turn*1000:0,total=[3,5,10,15,30].includes(c.total)?c.total*60000:0;return {turn,total,left:[total,total],since:null};}
function startClock(s,now=Date.now()){if(s.clock&&(s.clock.turn||s.clock.total))s.clock.since=now;}
// V68: carry the winner only across a direct, still-attached rematch.
function beginRematch(s,p,now=Date.now()){s.turn=p;s.openingWinner=p;startClock(s,now);return s;}
function captureRematch(r,p,sid,foreground){
 if(!r||r.bot||r.s.tournament||![0,1].includes(r.s.winner)||r.ids[p]!==sid||!r.ids.every(id=>id&&foreground.has(id)))return null;
 return {oldCode:r.code,requester:r.users[p],recipient:r.users[1-p],requesterSocket:sid,recipientSocket:r.ids[1-p],winner:r.users[r.s.winner]};
}
function rematchStarter(request,r,sid,uid,invite,rooms,foreground){
 if(!request||!invite||!r||rooms.get(request.oldCode)!==r||r.code!==request.oldCode||r.bot||r.s.tournament||![0,1].includes(r.s.winner)||request.recipient!==uid||request.recipientSocket!==sid)return null;
 if(invite.player_white!==request.requester||invite.player_black!==request.recipient||invite.status!=='invited'||invite.game_state?.turn!==null)return null;
 let p=r.users.indexOf(request.requester),q=r.users.indexOf(request.recipient);
 if(p<0||q<0||p===q||r.ids[p]!==request.requesterSocket||r.ids[q]!==request.recipientSocket||!foreground.has(r.ids[p])||!foreground.has(r.ids[q])||r.users[r.s.winner]!==request.winner)return null;
 return request.winner===invite.player_white?0:request.winner===invite.player_black?1:null;
}
function forgetRematches(sid){for(let [id,request] of rematchRequests)if(request.requesterSocket===sid||request.recipientSocket===sid)rematchRequests.delete(id);}
function elapsed(s,now){return s.clock?.since!=null?Math.max(0,now-s.clock.since):0;}
function debit(s,now){if(s.clock?.total)s.clock.left[s.turn]=Math.max(0,s.clock.left[s.turn]-elapsed(s,now));}
function moves(s,p,d){let sign=p? -1:1,dir=p?1:-1;let from=s.bar[p]?[-1]:s.b.map((n,i)=>n*sign>0?i:null).filter(i=>i!==null);let home=!s.bar[p]&&s.b.every((n,i)=>n*sign<=0||(p?i>=18:i<=5));let out=[];for(let f of from){let t=f===-1?(p?d-1:24-d):f+dir*d;if(t>=0&&t<24){if(s.b[t]*sign>=-1)out.push({f,t,d});}else if(home&&f!==-1){let dist=p?24-f:f+1;let farther=s.b.some((n,i)=>n*sign>0&&(p?i<f:i>f));if(d===dist||(d>dist&&!farther))out.push({f,t:24,d});}}return out;}
function apply(s,p,m){let sign=p?-1:1;if(m.f===-1)s.bar[p]--;else s.b[m.f]-=sign;if(m.t===24)s.off[p]++;else{if(s.b[m.t]===-sign){s.b[m.t]=0;s.bar[1-p]++;}s.b[m.t]+=sign;}s.dice.splice(s.dice.indexOf(m.d),1);}
function sequences(s,p){let all=[];for(let d of new Set(s.dice))for(let m of moves(s,p,d)){let c=botCopy(s);apply(c,p,m);let rest=sequences(c,p);if(!rest.length)all.push([m]);else for(let r of rest)all.push([m,...r]);}return all;}
function maximalSequences(s,p){let a=sequences(s,p);let max=Math.max(0,...a.map(x=>x.length));a=a.filter(x=>x.length===max);if(max===1&&s.dice.length===2){let high=Math.max(...a.map(x=>x[0].d));a=a.filter(x=>x[0].d===high);}return a;}
function legal(s){let a=maximalSequences(s,s.turn);let out=new Map();for(const seq of a){let path=[],first=seq[0];for(const m of seq){if(path.length&&(path.at(-1).t!==m.f||m.f===24))break;path.push(m);let v=path.length===1?first:{f:first.f,t:m.t,d:path.reduce((n,x)=>n+x.d,0),path:[...path]};let key=JSON.stringify([v.f,v.t,v.d]);let hits=v=>{let c=botCopy(s);for(let m of v.path||[v])apply(c,s.turn,m);return c.bar[1-s.turn]-s.bar[1-s.turn];};if(!out.has(key)||hits(v)>hits(out.get(key)))out.set(key,v);}}return [...out.values()];}
// V63 AI: legal end-position search, phase-aware strategic evaluation,
// exact weighted reply dice, and selective third-ply lookahead for Master.
// Dice generation is entirely independent of this solver.
function botCopy(s){return {b:[...s.b],bar:[...s.bar],off:[...s.off],dice:[...s.dice]};}
function botKey(c){return c.b.join(',')+'|'+c.bar.join(',')+'|'+c.off.join(',');}
function botEval(s,p){
 const terminal=who=>{let other=1-who,back=s.bar[other]>0||s.b.some((n,i)=>n*(other?-1:1)>0&&(who?i>=18:i<=5));return 5000+(s.off[other]===0?(back?1500:750):0);};
 if(s.off[p]===15)return terminal(p);if(s.off[1-p]===15)return -terminal(1-p);
 let b=s.b,contact=s.bar[0]+s.bar[1]>0||b.findLastIndex(n=>n>0)>b.findIndex(n=>n<0);
 const features=[];
 for(let q=0;q<2;q++){
  let z=q?-1:1,pip=s.bar[q]*25,home=0,homeStrength=0,made=0,prime=0,run=0,primeValue=0,anchors=0,buried=0,back=0,backCount=0,builders=0,blots=[],trapped=0,waste=0,holes=0,occupied=0;
  let nAt=d=>b[q?24-d:d-1]*z;
  for(let d=1;d<=24;d++){let n=nAt(d);if(n>0){pip+=n*d;back=Math.max(back,d);occupied++;if(d>18)backCount+=n;if(d<=2)buried+=Math.max(0,n-2);if(d<=6)waste+=n*Math.max(0,4-d);if(n===1)blots.push(d);if(d>=7&&d<=12&&n>2)builders+=Math.min(2,n-2);if(d>=19&&n>=2)anchors+=(d>=20&&d<=23?1.35:1);}
   if(n>=2){made++;run++;prime=Math.max(prime,run);if(d<=6){home++;homeStrength+=d>=4?1.23:1.0;}}else{if(run>=2)primeValue+=run*run;run=0;}if(d<=6&&n===0)holes++;}
  if(run>=2)primeValue+=run*run;
  // Opponent primes trap rear men; bar men are penalized by opponent home.
  for(let d=1;d<=24;d++){let n=nAt(d);if(n<=0)continue;let block=0,best=0;for(let k=d-1;k>=Math.max(1,d-7);k--){if(nAt(k)<=-2){block++;best=Math.max(best,block);}else block=0;}if(best>=3)trapped+=n*(best-2)*(best-2);}
  features.push({q,z,pip,home,homeStrength,made,prime,primeValue,anchors,buried,back,backCount,builders,blots,trapped,waste,holes,occupied,nAt});
 }
 let score=0;
 for(let q=0;q<2;q++){let f=features[q],o=features[1-q],sg=q===p?1:-1;
  let race=-f.pip*1.11+s.off[q]*4.8-f.waste*.40-f.buried*1.0-f.back*.24;
  if(!contact){race-=f.holes*.30*Math.min(1,(15-s.off[q])/8);score+=sg*race;continue;}
  let danger=0;
  for(let d of f.blots){let exposure=0;if(s.bar[1-q]){if(d<=6)exposure+=1.0;}
   else for(let k=d-1;k>=Math.max(1,d-12);k--){if(f.nAt(k)>=0)continue;let delta=d-k;if(delta<=6)exposure+=1.0;else exposure+=.34;}
   // A hit costs more when the point is already advanced and enemy home is strong.
   danger+=(1-Math.exp(-exposure*.57))*(2.7+(25-d)*.28+o.home*.9);}
  let pos=f.made*2.2+f.homeStrength*4.2+f.primeValue*.95+f.prime*2.8+f.anchors*6.8+f.builders*1.15-f.trapped*1.7-f.backCount*1.0-danger-f.buried*1.3-s.bar[q]*(8+o.home*3.5+o.home*o.home*.32);
  // Useful spare distribution, avoid unnecessarily stacked checkers.
  score+=sg*(race+pos);
 }
 return score;
}
// Existing game-rule callers also use this enumerator. Memoize equivalent
// intermediate states while retaining a legal maximal-length sequence.
function botTurns(s,p){
 let seen=new Set(),ends=new Map(),max=0,orig=s.dice.length;
 function walk(c,path){let key=botKey(c)+'|'+[...c.dice].sort().join(',');if(seen.has(key))return;seen.add(key);
  let next=[];for(let d of new Set(c.dice))for(let m of moves(c,p,d))next.push(m);
  if(!next.length){if(path.length>max){max=path.length;ends.clear();}if(path.length===max){let k=botKey(c)+(max===1?'|'+path[0]?.d:'');if(!ends.has(k))ends.set(k,{path,c});}return;}
  for(let m of next){let v=botCopy(c);apply(v,p,m);walk(v,[...path,m]);}
 }
 walk(botCopy(s),[]);let out=[...ends.values()];if(max===1&&orig===2){let high=Math.max(...out.map(x=>x.path[0].d));out=out.filter(x=>x.path[0].d===high);}return out;
}
function botRank(s,p){let by=new Map();for(let t of botTurns(s,p)){let key=botKey(t.c);if(!by.has(key))by.set(key,{...t,value:botEval(t.c,p)});}return [...by.values()].sort((a,b)=>b.value-a.value);}
function botRollState(c,a,b){let s=botCopy(c);s.dice=a===b?[a,a,a,a]:[a,b];return s;}
function botReplies(c,p,deadline){
 let replies=[],sum=0;
 if(c.off[p]===15)return {mean:botEval(c,p),replies:[]};
 for(let a=1;a<=6;a++)for(let b=a;b<=6;b++){
  if(Date.now()>deadline)return null;
  let weight=a===b?1:2,best=null,v=Infinity,rs=botRollState(c,a,b);
  for(let y of botTurns(rs,1-p)){let score=botEval(y.c,p);if(score<v){v=score;best=y.c;}}
  if(!best){best=rs;v=botEval(rs,p);}sum+=weight*v;replies.push({c:best,v,weight,a,b});
 }
 return {mean:sum/36,replies};
}
function botDeep(candidates,p,deadline){
 // Evaluate each finalist against the same representative future rolls.
 // The reply ply includes all 21 dice combinations with exact 36-outcome weights.
 let shortlist=candidates.slice(0,Math.min(3,candidates.length));if(shortlist.length<2)return null;
 const samples=[[1,2],[1,5],[2,3],[2,6],[3,4],[4,5],[5,6],[3,3]];
 let results=[];
 for(let x of shortlist){let sum=0,weightSum=0;
  // Group similar opponent replies; don't resimulate duplicate boards.
  let states=new Map();for(let r of x.reply.replies){let k=botKey(r.c),old=states.get(k);if(old)old.weight+=r.weight;else states.set(k,{...r});}
  // Highest-probability and worst reply boards are the most consequential.
  let chosen=[...states.values()].sort((a,b)=>b.weight-a.weight||a.v-b.v).slice(0,5);
  if(!chosen.length){results.push({...x,deep:x.score});continue;}
  for(let r of chosen){let own=0,n=0;
   for(let [a,b] of samples){if(Date.now()>deadline)return null;let v=-Infinity;if(r.c.off[1-p]===15)v=botEval(r.c,p);else for(let y of botTurns(botRollState(r.c,a,b),p))v=Math.max(v,botEval(y.c,p));if(!Number.isFinite(v))v=botEval(r.c,p);own+=v;n++;}
   sum+=(own/n-r.v)*r.weight;weightSum+=r.weight;
  }
  results.push({...x,deep:x.score+.34*sum/Math.max(1,weightSum)});
 }
 return results.sort((a,b)=>b.deep-a.deep)[0]?.path||null;
}
function botPlan(s,p,level='master',budget=2300){
 let ranked=botRank(s,p);if(ranked.length<=1)return ranked[0]?.path||[];
 // Always take a forced win; Easy otherwise plays noticeably weaker
 // legal turns, without cheating or deliberately wasting a mandatory die.
 if(ranked[0].c.off[p]===15&&level!=='easy')return ranked[0].path;
 if(level==='easy'){
  if(Math.random()<.70){let start=Math.floor(ranked.length*.55);return ranked[start+Math.floor(Math.random()*(ranked.length-start))].path;}
  return ranked[Math.floor(Math.random()*ranked.length)].path;
 }
 if(level==='hard')return ranked[0].path;
 let started=Date.now(),deadline=started+budget,replyDeadline=started+budget*.72,results=[];
 // Strongest positional candidates plus an exact expected best opponent reply.
 for(let x of ranked.slice(0,18)){let r=botReplies(x.c,p,replyDeadline);if(!r)break;results.push({...x,reply:r,score:x.value*.13+r.mean*.87});if(Date.now()>replyDeadline)break;}
 if(!results.length)return ranked[0].path;
 results.sort((a,b)=>b.score-a.score);
 return botDeep(results,p,deadline)||results[0].path;
}
// Master search runs outside the socket serial queue. Only one worker at a time
// on the small server; an active match is never held up by another bot's search.
const {Worker:MasterWorker}=require('node:worker_threads');
let masterWorkers=0;
function startMaster(r,p){
 if(r.botThinking||masterWorkers>=1)return false;
 let seq=r.s.seq,code=r.code,state=botCopy(r.s),done=false,worker,timer;
 r.botThinking=true;masterWorkers++;
 const complete=(path)=>{if(done)return;done=true;clearTimeout(timer);masterWorkers=Math.max(0,masterWorkers-1);r.botThinking=false;try{worker?.terminate();}catch{}
   if(rooms.get(code)!==r||r.s.seq!==seq||r.s.turn!==p||!r.s.rolled||r.s.winner!==null)return;
   r.botPlan=Array.isArray(path)?path:botPlan(r.s,p,'hard');r.botAt=Math.max(r.botAt||0,Date.now());
 };
 try{
  let source=[moves,apply,botCopy,botKey,botEval,botTurns,botRank,botRollState,botReplies,botDeep,botPlan].map(f=>f.toString()).join('\n')+'\nconst {parentPort,workerData}=require("node:worker_threads");parentPort.postMessage(botPlan(workerData.state,workerData.p,"master",2300));';
  worker=new MasterWorker(source,{eval:true,workerData:{state,p},resourceLimits:{maxOldGenerationSizeMb:64}});
  worker.once('message',complete);worker.once('error',()=>complete(null));worker.once('exit',()=>complete(null));
  timer=setTimeout(()=>complete(null),3400);
 }catch{complete(null);}
 return true;
}
function botFinish(r,p){let s=r.s;if(s.off[p]===15){let l=1-p;s.winner=p;s.points=s.off[l]>0?1:(s.bar[l]>0||s.b.some((n,i)=>n*(l?-1:1)>0&&(p?i>=18:i<=5)))?3:2;s.event={kind:'confirm',p};}else{end(s);s.event={kind:'confirm',p};}s.seq++;r.botPlan=null;}
async function autoRoll(r){let s=r.s;if(s.turn===null||s.rolled||s.winner!==null||(!r.ids.every(Boolean)&&s.clock?.since==null)){r.rollAt=null;return false;}let key=s.seq+':'+s.turn;if(r.rollKey!==key||!r.rollAt){r.rollKey=key;r.rollAt=Date.now()+1250;}if(Date.now()<r.rollAt)return false;let old=structuredClone(s);try{rollTurn(s);r.rollAt=null;if(r.bot){r.botPlan=null;r.botAt=Date.now()+2600;await storeBot(r);}else await query(db.from("games").update({game_state:s,updated_at:new Date().toISOString()}).eq("id",r.code).eq("status","active"));send(r);return true;}catch(e){r.s=old;throw e;}}
async function botTick(r){let s=r.s;if(s.autoConfirmAt!=null)return;if(r.level==='master'&&s.turn===1&&s.rolled&&s.winner===null&&!r.botPlan&&!r.botThinking)startMaster(r,1);if(s.winner!==null){if(!r.scored){await storeBot(r);if(r.s.winner!==null)await botStatus(r.users[0]);send(r);}return;}if(Date.now()<(r.botAt||0))return;let p=1;if(s.turn===null){if(s.opening[p]!==null)return;s.opening[p]=rollDie();s.faces=s.opening.filter(x=>x!==null);s.event={kind:'opening',p};if(s.opening.every(x=>x!==null)){s.event.openingFaces=[...s.opening];if(s.opening[0]===s.opening[1]){s.event.tie=true;s.opening=[null,null];}else{s.turn=s.opening[0]>s.opening[1]?0:1;s.openingWinner=s.turn;}}s.seq++;}else if(blocked(s)){let q=s.turn;end(s);s.event={kind:'autoPass',p:q};s.seq++;r.botPlan=null;}else if(s.turn!==p)return;else if(!s.rolled){let a=rollDie(),b=rollDie();s.opening=[null,null];s.openingWinner=null;s.dice=a===b?[a,a,a,a]:[a,b];s.faces=[a,b];s.rolled=true;s.history=[];s.event={kind:'roll',p};s.seq++;r.botPlan=null;}else{if(r.level==='master'&&!r.botPlan){startMaster(r,p);return;}r.botPlan??=botPlan(s,p,r.level);let m=r.botPlan.shift();if(m){apply(s,p,m);s.event={kind:'move',p,...m};s.seq++;if(s.off[p]===15)botFinish(r,p);}else botFinish(r,p);}r.botAt=Date.now()+(['roll','opening'].includes(s.event.kind)?2600:950);await storeBot(r);if(r.s.winner!==null)await botStatus(r.users[0]);send(r);}
// V64: totals are read only after the result is persisted, never guessed by the client.
async function gameFinalTotals(game){
 let totals=[0,0],{bot,level,users,tournament}=game;
 if(bot){
  let rows=await query(db.from('bot_results').select('winner,points').eq('user_id',users[0]).eq('level',level));
  for(let row of rows)if(row.winner===0||row.winner===1)totals[row.winner]+=Number(row.points)||0;
 }else if(tournament){
  let rows=await query(db.from('games').select('player_white,player_black,game_state').eq('status','finished').eq('game_state->>tournament',tournament).or(`and(player_white.eq.${users[0]},player_black.eq.${users[1]}),and(player_white.eq.${users[1]},player_black.eq.${users[0]})`));
  for(let row of rows){let state=row.game_state;if(state?.winner!==0&&state?.winner!==1)continue;let winner=state.winner===0?row.player_white:row.player_black,p=users.indexOf(winner);if(p>=0)totals[p]+=Number(state.points)||0;}
 }else{
  let rows=await query(db.from('game_results').select('winner_id,points').or(`and(winner_id.eq.${users[0]},loser_id.eq.${users[1]}),and(winner_id.eq.${users[1]},loser_id.eq.${users[0]})`));
  for(let row of rows){let p=users.indexOf(row.winner_id);if(p>=0)totals[p]+=Number(row.points)||0;}
 }
 return totals;
}
function emitFinalTotals(r){
 const game={code:r.code,bot:!!r.bot,level:r.level,users:[...r.users],tournament:r.s.tournament},ids=[...r.ids],request=Symbol();
 r.finalTotalsRequest=request;
 function publish(totals){if(r.code!==game.code||r.finalTotalsRequest!==request)return;for(let p=0;p<2;p++)if(ids[p]&&!(game.bot&&p===1))io.to(ids[p]).emit('gameFinalTotals',{code:game.code,mine:totals?.[p]??null,theirs:totals?.[1-p]??null});}
 gameFinalTotals(game).then(publish).catch(()=>publish(null));
}
function send(r){if(r.s.tournament)io.to('watch:'+r.code).emit('tWatch',{...r.s,history:undefined,code:r.code});for(let p=0;p<2;p++)if(r.ids[p]&&!(r.bot&&p===1))io.to(r.ids[p]).emit('state',{...r.s,history:undefined,bot:!!r.bot,botLevel:r.bot?r.level:null,serverNow:Date.now(),token:r.tokens[p],undoCount:r.s.history.length,p,code:r.code,ready:r.ids.length===2&&r.ids.every(Boolean),legal:r.s.rolled&&r.s.winner===null?legal(r.s):[]});if(r.s.winner!==null){emitFinalTotals(r);if(r.availabilityFinished!==r.code){r.availabilityFinished=r.code;void refresh();}}}

function blocked(s){return s.turn!==null&&s.winner===null&&s.rolled&&s.off[s.turn]!==15&&s.dice.length>0&&!legal(s).length;}
function closed(s,p){return s.bar[p]>0&&[1,2,3,4,5,6].every(d=>!moves(s,p,d).length);}
function rollTurn(s){let a=rollDie(),b=rollDie();s.opening=[null,null];s.openingWinner=null;s.dice=a===b?[a,a,a,a]:[a,b];s.faces=[a,b];s.rolled=true;s.history=[];s.event={kind:"roll",p:s.turn};s.seq++;}
function end(s){delete s.autoConfirmAt;s.turn=1-s.turn;s.dice=[];s.rolled=false;s.history=[];s.faces=[];s.openingWinner=null;s.opening=[null,null];if(closed(s,s.turn)&&!closed(s,1-s.turn)){s.skipped=s.turn;s.turn=1-s.turn;}else s.skipped=null;}
const {createClient}=require('@supabase/supabase-js');
const db=createClient(process.env.SUPABASE_URL,process.env.SUPABASE_SECRET_KEY,{auth:{persistSession:false,autoRefreshToken:false}});
const online=new Map(),foregroundSockets=new Set();
function isPlayerActive(id){return [...(online.get(id)||[])].some(sid=>foregroundSockets.has(sid));}
function isPlayerAvailable(id){
 if(!isPlayerActive(id))return false;
 for(let r of rooms.values())if(r.s.winner===null&&r.users.some((u,p)=>u===id&&r.ids[p]&&foregroundSockets.has(r.ids[p])))return false;
 return true;
}
function requireAvailable(id){if(!isPlayerAvailable(id))throw Error('החבר אינו פעיל ופנוי למשחק כרגע');}

async function query(q){let {data,error}=await q;if(error)throw Error(error.message);return data;}
async function savedBot(uid){return query(db.from('bot_games').select('*').eq('user_id',uid).maybeSingle());}
async function botStatus(uid){let row=await savedBot(uid);notify(uid,'botSaved',!!row);notify(uid,'botSavedInfo',row?{id:row.game_id,level:row.level,turn:row.game_state?.turn}:null);}
async function storeBot(r){if(r.s.winner!==null){await saveBotResult(r);await query(db.from('bot_games').delete().eq('user_id',r.users[0]).eq('game_id',r.code));}else await query(db.from('bot_games').upsert({user_id:r.users[0],game_id:r.code,level:r.level,game_state:r.s}));}
async function botScores(id){let rows=await query(db.from('bot_results').select('level,winner,points').eq('user_id',id));let totals={easy:[0,0],hard:[0,0],master:[0,0]};for(let row of rows)totals[row.level][row.winner]+=row.points;notify(id,'botScores',totals);}
async function saveBotResult(r){if(!r.bot||r.scored||r.s.winner===null)return;await query(db.from('bot_results').upsert({game_id:r.code,user_id:r.users[0],level:r.level,winner:r.s.winner,points:r.s.points},{onConflict:'game_id',ignoreDuplicates:true}));r.scored=true;await botScores(r.users[0]);}
function notify(id,event,data){for(const sid of online.get(id)||[])io.to(sid).emit(event,data);}
async function dashboard(id){let profile=await query(db.from('profiles').select('*').eq('id',id).maybeSingle());let links=await query(db.from('friendships').select('*').or(`user_id.eq.${id},friend_id.eq.${id}`));let friends=[];for(let l of links){let other=l.user_id===id?l.friend_id:l.user_id;let u=await query(db.from('profiles').select('id,username').eq('id',other).single());let results=await query(db.from('game_results').select('*').or(`and(winner_id.eq.${id},loser_id.eq.${other}),and(winner_id.eq.${other},loser_id.eq.${id})`));let resets=await query(db.from('reset_requests').select('*').or(`and(requested_by.eq.${id},requested_from.eq.${other}),and(requested_by.eq.${other},requested_from.eq.${id})`).eq('status','pending'));friends.push({...u,link:l,online:isPlayerActive(other),available:isPlayerAvailable(other),mine:results.filter(x=>x.winner_id===id).reduce((a,x)=>a+x.points,0),theirs:results.filter(x=>x.winner_id===other).reduce((a,x)=>a+x.points,0),reset:resets[0]});}let games=await query(db.from('games').select('id,player_white,player_black,status,game_state,updated_at').or(`player_white.eq.${id},player_black.eq.${id}`).in('status',['active','invited']));notify(id,'dashboard',{profile,friends,games:games.map(({game_state,...g})=>({...g,clock:game_state?.clock,strict:game_state?.strict===true,tournament:game_state?.tournament,turn:game_state?.turn??null}))});}
async function refresh(){await Promise.allSettled([...online.keys()].map(dashboard));}
let queue=Promise.resolve();function serial(fn){let task=queue.then(fn);queue=task.catch(()=>{});return task;}
io.use(async(sock,next)=>{try{let {data,error}=await db.auth.getUser(sock.handshake.auth.token);if(error||!data.user)throw Error();sock.uid=data.user.id;next();}catch{next(Error('Authentication required'));}});

async function tournaments(){return query(db.from('tournaments').select('*').order('created_at',{ascending:false}));}
async function tSave(t){await query(db.from('tournaments').upsert(t));}
async function tBroadcast(){let rows=await tournaments(), reset=await query(db.from('tournament_settings').select('*').eq('id',1).maybeSingle());let totals={};for(let t of rows.filter(x=>x.status==='done'&&(!reset||x.finished_at>reset.reset_at))){let awards=TE.awards(t.players.length);for(let [i,id] of t.ranking.entries()){let p=t.players.find(x=>x.id===id);if(!p)continue;let a=totals[id]??={id,name:p.name,points:0,wins:0,played:0};a.name=p.name;a.points+=awards[i]||0;a.wins+=i===0?1:0;a.played++;}}for(let uid of online.keys())notify(uid,'tList',{rows:rows.filter(t=>t.players.some(p=>p.id===uid)),leader:Object.values(totals).sort((a,b)=>b.points-a.points||b.wins-a.wins||a.name.localeCompare(b.name)),admin:uid===process.env.TOURNAMENT_ADMIN_ID});}
async function tNext(t){if(TE.isNew(t)){TE.schedule(t);await tSave(t);await ensureTournamentGame(t);return;}let alive=t.players.filter(p=>!t.out.includes(p.id));if(t.mode==='black'&&alive.length===1){t.ranking=[alive[0].id,...t.out.slice().reverse()];t.status='done';t.finished_at=new Date().toISOString();t.current=null;await tSave(t);return;}let pair;if(t.mode==='league'){pair=t.pairs.find(x=>!x.done);if(!pair){t.ranking=t.players.slice().sort((a,b)=>b.wins-a.wins||b.score-a.score||a.seed-b.seed).map(p=>p.id);t.status='done';t.finished_at=new Date().toISOString();t.current=null;await tSave(t);return;}}else{let candidates=[];for(let i=0;i<alive.length;i++)for(let j=i+1;j<alive.length;j++){let a=alive[i],b=alive[j];candidates.push({a:a.id,b:b.id,n:a.played+b.played,last:a.last+b.last});}pair=candidates.sort((a,b)=>a.n-b.n||a.last-b.last)[0];}let state=fresh({strict:t.strict});state.tournament=t.id;let id=crypto.randomUUID();t.current={id,a:pair.a,b:pair.b};await tSave(t);await ensureTournamentGame(t);}
async function ensureTournamentGame(t){for(let c of TE.live(t)){let g=await query(db.from("games").select("id").eq("id",c.id).maybeSingle());if(!g){let state=fresh({strict:t.strict});state.tournament=t.id;await query(db.from("games").insert({id:c.id,player_white:c.a,player_black:c.b,status:"active",game_state:state}));}}}
async function finishMatch(r,actor,points){if(!r.s.tournament)return query(db.rpc('finish_game',{gid:r.code,actor,final_state:r.s,score:points}));await query(db.from('games').update({status:'finished',game_state:r.s,updated_at:new Date().toISOString()}).eq('id',r.code));await tAdvance(r.s.tournament,r.code,r.users[r.s.winner],points);}
async function tAdvance(id,gid,winner,points){let t=await query(db.from('tournaments').select('*').eq('id',id).single());if(TE.isNew(t)){if(TE.result(t,gid,winner,points)){await tSave(t);await ensureTournamentGame(t);await tBroadcast();await refresh();}return;}if(t.current?.id!==gid)return;let loser=t.current.a===winner?t.current.b:t.current.a;let w=t.players.find(p=>p.id===winner),l=t.players.find(p=>p.id===loser);w.score+=points;l.loss+=points;w.played++;l.played++;w.last=l.last=Date.now();if(t.mode==='black'){w.wins++;if(l.loss>=t.target)t.out.push(l.id);}else{let pair=t.pairs.find(x=>!x.done);pair[winner===pair.a?'sa':'sb']+=points;if(Math.max(pair.sa,pair.sb)>=t.target){pair.done=true;w.wins++;}}t.current=null;await tSave(t);await tNext(t);await tBroadcast();await refresh();}

io.on('connection',sock=>{let uid=sock.uid,r,p;let set=online.get(uid)||new Set();set.add(sock.id);online.set(uid,set);foregroundSockets.add(sock.id);refresh();botScores(uid).catch(e=>sock.emit('err',e.message));botStatus(uid).catch(e=>sock.emit('err',e.message));function on(name,fn){sock.on(name,(...args)=>serial(()=>{if(!sock.connected)return;return (async()=>{if(r&&rooms.get(r.code)===r&&['roll','move','undo','confirm'].includes(name)&&!blocked(r.s)&&await expire(r))return;return fn(...args)})()}).catch(e=>sock.emit('err',e.message)));}on('presence',async visible=>{let before=foregroundSockets.has(sock.id);if(visible===true)foregroundSockets.add(sock.id);else foregroundSockets.delete(sock.id);if(before!==foregroundSockets.has(sock.id))await refresh();});async function persist(){if(r.bot){await storeBot(r);if(r.s.winner!==null)await botStatus(uid);r.botAt=Date.now()+(["roll","opening"].includes(r.s.event?.kind)?2600:950);send(r);return;}if(blocked(r.s)){r.passAt=Date.now()+2600;}else r.passAt=null;await query(db.from('games').update({game_state:r.s,status:r.s.winner===null?'active':'finished',updated_at:new Date().toISOString()}).eq('id',r.code));send(r);}
async function attach(id){let g=await query(db.from('games').select('*').eq('id',id).single());let nextP=g.player_white===uid?0:g.player_black===uid?1:-1;if(nextP<0||g.status!=='active')throw Error('המשחק אינו זמין');if(r&&r.code!==id){forgetRematches(sock.id);if(r.bot&&r.ids[0]===sock.id)rooms.delete(r.code);else if(r.ids[p]===sock.id){r.ids[p]=null;send(r);}}p=nextP;r=rooms.get(id);if(!r){r={code:id,ids:[null,null],tokens:[null,null],users:[g.player_white,g.player_black],s:g.game_state};rooms.set(id,r);}r.ids[p]=sock.id;if(blocked(r.s)&&!r.passAt)r.passAt=Date.now()+2600;send(r);}
async function accepted(other){let rows=await query(db.from('friendships').select('id').or(`and(user_id.eq.${uid},friend_id.eq.${other}),and(user_id.eq.${other},friend_id.eq.${uid})`).eq('status','accepted'));if(!rows.length)throw Error('נדרשת חברות מאושרת');}
on('tList',tBroadcast);
on('tCreate',async d=>{let ids=[uid,...new Set(d.ids||[])].filter((x,i,a)=>a.indexOf(x)===i);if(ids.length<3||ids.length>16)throw Error('נדרשים 3–16 שחקנים');if(![2,3,5,7,9,11].includes(d.target))throw Error('יעד לא תקין');for(let id of ids.slice(1))await accepted(id);let profiles=await query(db.from('profiles').select('id,username').in('id',ids));if(profiles.length!==ids.length)throw Error('שחקן חסר');let players=profiles.map((p,i)=>({id:p.id,name:p.username,accepted:p.id===uid,score:0,loss:0,wins:0,played:0,last:0,seed:i}));await tSave({id:crypto.randomUUID(),owner:uid,players,mode:d.mode==='black'?'black':'knockout',target:d.target,strict:!!d.strict,status:'waiting',out:[],pairs:[],ranking:[]});await tBroadcast();});
on('tAccept',async id=>{let t=await query(db.from('tournaments').select('*').eq('id',id).single());let p=t.players.find(x=>x.id===uid);if(!p||t.status!=='waiting')throw Error('הזמנה לא זמינה');p.accepted=true;await tSave(t);await tBroadcast();});
on('tStart',async id=>{let t=await query(db.from('tournaments').select('*').eq('id',id).single());if(t.owner!==uid||t.status!=='waiting'||!t.players.every(p=>p.accepted))throw Error('ממתינים לאישור כולם');let others=await tournaments();if(others.some(x=>x.id!==id&&x.status==='active'&&x.players.some(p=>t.players.some(q=>q.id===p.id))))throw Error('אחד המשתתפים כבר בטורניר פעיל');TE.init(t);await tSave(t);await ensureTournamentGame(t);await tBroadcast();await refresh();});
on('tWatch',async d=>{let id=typeof d==='string'?d:d?.id,gid=typeof d==='string'?null:d?.gid;let t=await query(db.from('tournaments').select('*').eq('id',id).single());let m=TE.live(t).find(x=>!gid||x.id===gid);if(!t.players.some(p=>p.id===uid)||!m)throw Error('אין משחק לצפייה');let g=await query(db.from('games').select('*').eq('id',m.id).single());for(let room of sock.rooms)if(room.startsWith('watch:'))sock.leave(room);sock.join('watch:'+g.id);let state=rooms.get(g.id)?.s||g.game_state;sock.emit('tWatch',{...state,history:undefined,code:g.id});});
on('tUnwatch',()=>{for(let room of sock.rooms)if(room.startsWith('watch:'))sock.leave(room);});
on('tReset',async()=>{if(uid!==process.env.TOURNAMENT_ADMIN_ID)throw Error('אין הרשאה');await query(db.from('tournament_settings').upsert({id:1,reset_at:new Date().toISOString()}));await tBroadcast();});
on('profile',async name=>{name=String(name).trim().slice(0,40);if(!name)throw Error('יש להזין שם');let existing=await query(db.from('profiles').select('id').eq('id',uid).maybeSingle());if(existing)throw Error('לא ניתן לשנות שם ללא איפוס החשבון');for(let i=0;;i++){let {error}=await db.from('profiles').insert({id:uid,username:name});if(!error)break;if(error.code==='23505'&&error.message.includes('profiles_username_unique'))throw Error('שם המשתמש כבר תפוס, אנא בחר שם אחר');if(i<4&&error.code==='23505'&&error.message.includes('friend_code'))continue;throw Error(error.message);}await refresh();});
on('deleteProfile',async()=>{let ts=await tournaments();if(ts.some(t=>t.status!=='done'&&t.players.some(x=>x.id===uid)))throw Error('יש לסיים את הטורניר לפני מחיקת הפרופיל');await query(db.rpc('delete_player_profile',{actor:uid}));for(const [id,room] of rooms){if(room.users.includes(uid)){rooms.delete(id);for(const sid of room.ids){if(sid){let peer=io.sockets.sockets.get(sid);if(peer){peer.emit('expired');if(peer.uid!==uid)peer.disconnect(true);}}}}}for(const sid of online.get(uid)||[]){let peer=io.sockets.sockets.get(sid);if(peer){peer.emit('profileDeleted');if(peer!==sock)peer.disconnect(true);}}r=null;await refresh();});
// Signed share links: possession of the link is the inviter's consent.
function inviteSignature(id){return crypto.createHmac('sha256',process.env.FRIEND_INVITE_SECRET||process.env.SUPABASE_SECRET_KEY).update('friend-invite-v1:'+id).digest('hex');}
on('friendInviteLink',async()=>{let profile=await query(db.from('profiles').select('id').eq('id',uid).maybeSingle());if(profile)sock.emit('friendInviteLink',uid+'.'+inviteSignature(uid));});
on('redeemFriendInvite',async token=>{let fail=message=>sock.emit('friendInviteRedeemed',{ok:false,message});if(typeof token!=='string'||! /^[0-9a-f-]{36}\.[0-9a-f]{64}$/i.test(token))return fail('קישור חברות לא תקין');let [other,sig]=token.split('.');if(!crypto.timingSafeEqual(Buffer.from(sig,'hex'),Buffer.from(inviteSignature(other),'hex')))return fail('קישור חברות לא תקין');if(other===uid)return fail('זה הקישור האישי שלך');let profiles=await query(db.from('profiles').select('id').in('id',[uid,other]));if(profiles.length!==2)return fail('לא נמצאו שני פרופילים פעילים');let existing=await query(db.from('friendships').select('id,status').or(`and(user_id.eq.${uid},friend_id.eq.${other}),and(user_id.eq.${other},friend_id.eq.${uid})`));if(!existing.length)await query(db.from('friendships').insert({user_id:other,friend_id:uid,status:'accepted'}));else for(let link of existing)if(link.status!=='accepted')await query(db.from('friendships').update({status:'accepted'}).eq('id',link.id));sock.emit('friendInviteRedeemed',{ok:true});await refresh();});
on('friend',async code=>{if(!/^\d{8}$/.test(String(code)))throw Error('מספר מזהה לא תקין');let u=await query(db.from('profiles').select('id').eq('friend_code',code).single());if(u.id===uid)return;let existing=await query(db.from('friendships').select('id').or(`and(user_id.eq.${uid},friend_id.eq.${u.id}),and(user_id.eq.${u.id},friend_id.eq.${uid})`));if(!existing.length)await query(db.from('friendships').insert({user_id:uid,friend_id:u.id}));await refresh();});
on('acceptFriend',async id=>{await query(db.from('friendships').update({status:'accepted'}).eq('id',id).eq('friend_id',uid).eq('status','pending'));await refresh();});
on('removeFriend',async id=>{if(typeof id!=='string'||! /^[0-9a-f-]{36}$/i.test(id))throw Error('חברות לא תקינה');let link=await query(db.from('friendships').select('*').eq('id',id).or(`user_id.eq.${uid},friend_id.eq.${uid}`).maybeSingle());if(!link)throw Error('החברות אינה זמינה');let other=link.user_id===uid?link.friend_id:link.user_id;await query(db.from('reset_requests').delete().or(`and(requested_by.eq.${uid},requested_from.eq.${other}),and(requested_by.eq.${other},requested_from.eq.${uid})`).eq('status','pending'));await query(db.from('friendships').delete().eq('id',id).or(`user_id.eq.${uid},friend_id.eq.${uid}`));await refresh();});
async function ensureNoPendingInvite(){let pending=await query(db.from('games').select('id').eq('player_white',uid).eq('status','invited').limit(1));if(pending.length)throw Error('כבר קיימת הזמנה ממתינה. יש לבטל אותה לפני שליחת הזמנה חדשה.');}
on('invite',async data=>{let other=typeof data==='string'?data:data.other;await accepted(other);requireAvailable(other);await ensureNoPendingInvite();let state=fresh({...data?.clock,strict:data?.strict===true});let sender=await query(db.from('profiles').select('username').eq('id',uid).single());requireAvailable(other);let row=await query(db.from('games').insert({player_white:uid,player_black:other,status:'invited',game_state:state}).select('id').single());notify(other,'gameInvite',{id:row.id,player_white:uid,player_black:other,status:'invited',name:sender.username,clock:state.clock,strict:state.strict});await refresh();});
on('cancelInvite',async id=>{let rows=await query(db.from('games').delete().eq('id',id).or(`player_white.eq.${uid},player_black.eq.${uid}`).eq('status','invited').select('id'));if(!rows.length){await refresh();throw Error('ההזמנה כבר אינה ממתינה לאישור');}rematchRequests.delete(id);await refresh();});
on('acceptGame',async data=>{
 let id=typeof data==='string'?data:data?.id;if(typeof id!=='string')throw Error('הזמנה לא תקינה');
 let patch={status:'active'},request=rematchRequests.get(id);
 if(request&&data?.oldCode===request.oldCode){
  let invite=await query(db.from('games').select('player_white,player_black,status,game_state').eq('id',id).eq('player_black',uid).eq('status','invited').maybeSingle());
  let starter=rematchStarter(rematchRequests.get(id),r,sock.id,uid,invite,rooms,foregroundSockets);
  if(starter!==null)patch.game_state=beginRematch(invite.game_state,starter);
 }
 let rows=await query(db.from('games').update(patch).eq('id',id).eq('player_black',uid).eq('status','invited').select('id,player_white'));
 if(!rows.length)throw Error('ההזמנה כבר אינה זמינה');rematchRequests.delete(id);await attach(id);notify(rows[0].player_white,'invitationAccepted',id);await refresh();
});on('resume',async data=>{await attach(data.code);await refresh();});on('openGame',async id=>{await attach(id);await refresh();});
on('reset',async other=>{await accepted(other);let a=await query(db.from('reset_requests').select('*').or(`and(requested_by.eq.${uid},requested_from.eq.${other}),and(requested_by.eq.${other},requested_from.eq.${uid})`).eq('status','pending'));if(!a.length)await query(db.from('reset_requests').insert({requested_by:uid,requested_from:other}));await refresh();});on('cancelReset',async id=>{await query(db.from('reset_requests').delete().eq('id',id).eq('requested_by',uid).eq('status','pending'));await refresh();});on('approveReset',async id=>{await query(db.rpc('approve_score_reset',{request_id:id,actor:uid}));await refresh();});
on('deleteGame',async id=>{if(typeof id!=='string'||! /^[0-9a-f-]{36}$/i.test(id))throw Error('משחק לא תקין');let g=await query(db.from('games').select('id,player_white,player_black,status,game_state').eq('id',id).maybeSingle());if(g?.game_state?.tournament)throw Error('לא ניתן למחוק משחק טורניר');if(!g||g.status!=='active'||![g.player_white,g.player_black].includes(uid))throw Error('המשחק אינו זמין למחיקה');let room=rooms.get(id);if(room&&await expire(room)&&room.s.winner!==null)throw Error('המשחק כבר הסתיים');let deleted=await query(db.from('games').delete().eq('id',id).eq('status','active').select('id'));if(!deleted.length)throw Error('המשחק כבר אינו פעיל');rooms.delete(id);for(const user of [g.player_white,g.player_black])notify(user,'gameDeleted',id);if(r?.code===id)r=null;await refresh();});
on('resetBotScore',async level=>{if(!['easy','hard','master'].includes(level))return;await query(db.from('bot_results').delete().eq('user_id',uid).eq('level',level));await botScores(uid);});function detachCurrent(){forgetRematches(sock.id);if(r?.bot){if(r.ids[0]===sock.id)rooms.delete(r.code);}else if(r&&r.ids[p]===sock.id){r.ids[p]=null;send(r);}r=null;}
function attachBot(row){detachCurrent();for(let [id,room] of rooms)if(room.bot&&room.users[0]===uid){io.to(room.ids[0]).emit('expired');rooms.delete(id);}p=0;r={bot:true,level:row.level,code:row.game_id,ids:[sock.id,'computer'],tokens:[null,null],users:[uid,null],s:row.game_state,botAt:Date.now()+1450};rooms.set(r.code,r);send(r);}
on('botGame',async config=>{if(await savedBot(uid))throw Error('יש משחק שמור. המשך או מחק אותו תחילה.');let row={user_id:uid,level:['easy','hard','master'].includes(config?.level)?config.level:'master',game_id:'bot-'+crypto.randomUUID(),game_state:fresh({strict:config?.strict===true})};await query(db.from('bot_games').insert(row));attachBot(row);await botStatus(uid);await refresh();});
on('resumeBot',async()=>{let row=await savedBot(uid);if(!row)throw Error('אין משחק שמור');attachBot(row);await refresh();});
on('refreshGame',async data=>{
 const code=String(data?.code||'');try{
  if(!code)throw Error('לא נמצא משחק לרענון');
  if(r&&rooms.get(code)===r&&r.users[p]===uid&&r.ids[p]===sock.id){send(r);}
  else if(data?.bot===true){let row=await savedBot(uid);if(!row||row.game_id!==code)throw Error('המשחק השמור כבר אינו זמין');attachBot(row);}
  else{await attach(code);}
  sock.emit('gameRefreshed',{code});
 }catch(e){sock.emit('gameRefreshFailed',{code,message:e.message||'הרענון נכשל'});}
});
on('deleteBot',async()=>{for(let [id,room] of rooms)if(room.bot&&room.users[0]===uid){io.to(room.ids[0]).emit('expired');rooms.delete(id);}await query(db.from('bot_games').delete().eq('user_id',uid));await botStatus(uid);});
on('leave',async()=>{forgetRematches(sock.id);if(r?.bot){if(r.ids[0]===sock.id)rooms.delete(r.code);r=null;sock.emit('expired');await botStatus(uid);await refresh();return;}if(r&&r.ids[p]===sock.id){r.ids[p]=null;send(r);}r=null;sock.emit('expired');await refresh();});
function active(){return r&&rooms.get(r.code)===r&&r.ids[p]===sock.id&&(r.ids.every(Boolean)||r.s.clock?.since!=null);}
on('roll',async()=>{if(!active())return;let s=r.s;if(s.turn===null){if(s.opening[p]!==null)return;s.opening[p]=rollDie();s.faces=s.opening.filter(x=>x!==null);s.event={kind:'opening',p};s.seq++;if(s.opening.every(x=>x!==null)){s.event.openingFaces=[...s.opening];if(s.opening[0]===s.opening[1]){s.event.tie=true;s.opening=[null,null];}else{s.turn=s.opening[0]>s.opening[1]?0:1;s.event.openingWinner=s.turn;s.openingWinner=s.turn;startClock(s);}}await persist();return;}if(s.turn!==p||s.rolled||s.winner!==null||(closed(s,p)&&!closed(s,1-p)))return;s.skipped=null;let a=rollDie(),b=rollDie();s.opening=[null,null];s.openingWinner=null;s.dice=a===b?[a,a,a,a]:[a,b];s.rolled=true;s.faces=[a,b];s.history=[];s.event={kind:'roll',p};s.seq++;await persist();});
on('move',async m=>{if(!active())return;let s=r.s;if(s.turn!==p||!s.rolled||s.winner!==null||s.autoConfirmAt!=null)return;let v=legal(s).find(x=>x.f===m?.f&&x.t===m?.t&&x.d===m?.d);if(!v)return;if(!s.strict)s.history.push({b:[...s.b],bar:[...s.bar],off:[...s.off],dice:[...s.dice],move:v});for(const step of v.path||[v])apply(s,p,step);s.event={kind:'move',p,...v};s.seq++;if(s.off[p]===15||(s.strict&&!s.dice.length)){await completeTurn(s);return;}await persist();});
on('undo',async()=>{if(!active())return;let s=r.s;if(s.strict||s.turn!==p||!s.rolled||s.winner!==null||s.autoConfirmAt!=null||!s.history.length||blocked(s))return;let h=s.history.pop();Object.assign(s,{b:h.b,bar:h.bar,off:h.off,dice:h.dice});s.event={kind:'undo',p,f:h.move.t,t:h.move.f};s.seq++;await persist();});
on('confirm',async()=>{if(!active())return;let s=r.s;if(s.strict||s.turn!==p||!s.rolled||s.winner!==null||s.autoConfirmAt!=null||legal(s).length||blocked(s))return;await completeTurn(s);});async function completeTurn(s){if(r.bot){botFinish(r,p);await persist();return;}if(s.off[p]===15){let loser=1-p;let points=s.off[loser]>0?1:(s.bar[loser]>0||s.b.some((n,i)=>n*(loser?-1:1)>0&&(p?i>=18:i<=5)))?3:2;s.winner=p;s.points=points;if(s.clock)s.clock.since=null;s.event={kind:'confirm',p};s.seq++;await finishMatch(r,uid,points);send(r);await refresh();}else{let now=Date.now();debit(s,now);end(s);startClock(s,now);if(!s.strict)s.event={kind:'confirm',p};s.seq++;await persist();}}
on('again',async()=>{
 if(!r||rooms.get(r.code)!==r||r.ids[p]!==sock.id||![0,1].includes(r.s.winner)||r.s.tournament)return;
 const old=r;
 if(old.bot){
  const winner=old.s.winner;await saveBotResult(old);
  if(r!==old||rooms.get(old.code)!==old||old.ids[0]!==sock.id)return;
  rooms.delete(old.code);old.code='bot-'+crypto.randomUUID();rooms.set(old.code,old);old.scored=false;
  old.s=beginRematch(fresh({strict:old.s.strict}),winner);
  old.botPlan=null;old.rollAt=null;old.rollKey=null;old.forcedKey=null;old.botAt=Date.now()+1450;
  await storeBot(old);await botStatus(uid);send(old);return;
 }
 const other=old.users[1-p],oldCode=old.code;
 await ensureNoPendingInvite();requireAvailable(other);
 let rows=await query(db.from('games').insert({player_white:uid,player_black:other,status:'invited',game_state:fresh({strict:old.s.strict,turn:old.s.clock?.turn/1000,total:old.s.clock?.total/60000})}).select('id'));
 let request=captureRematch(old,p,sock.id,foregroundSockets);
 if(r===old&&rooms.get(oldCode)===old&&request)rematchRequests.set(rows[0].id,request);
 notify(other,'rematchOffer',{id:rows[0].id,oldCode});sock.emit('rematchSent',{id:rows[0].id,oldCode});await refresh();
});sock.on('disconnect',()=>{forgetRematches(sock.id);if(r?.bot){if(r.ids[0]===sock.id)rooms.delete(r.code);r=null;}if(r&&r.ids[p]===sock.id){r.ids[p]=null;send(r);}foregroundSockets.delete(sock.id);set.delete(sock.id);if(!set.size)online.delete(uid);refresh();});});
// V70: auto-play a die with one currently legal first move, even if playing
// the other die first would create different options. Preserve maximal dice usage.
function forcedMoves(s){
 const p=s.turn,paths=maximalSequences(s,p);if(!paths.length)return [];
 const key=m=>m.f+':'+m.t+':'+m.d;
 const first=new Map(paths.map(path=>[key(path[0]),path[0]]));if(first.size===1)return [first.values().next().value];
 // V71: a checker on the bar always leaves the choice of entry to the player
 // when distinct legal entry points are available. A single entry stays automatic.
 if(s.bar[p]>0)return [];
 const ends=new Set(),byFirst=new Map();
 for(const path of paths){const c=botCopy(s);for(const m of path)apply(c,p,m);
  const result=botKey(c)+'|'+c.dice.slice().sort().join(','),k=key(path[0]);ends.add(result);
  if(!byFirst.has(k))byFirst.set(k,new Set());byFirst.get(k).add(result);
 }
 if(ends.size===1)return [paths[0][0]];
 for(const [k,m] of first)if(byFirst.get(k).size===ends.size&&paths.every(path=>path.some(step=>key(step)===k)))return [m];
 // When the player has only one checker/target for this die, play it now.
 // These are first steps of maximal legal sequences, never illegal moves.
 const byDie=new Map();for(const m of first.values()){if(!byDie.has(m.d))byDie.set(m.d,[]);byDie.get(m.d).push(m);}
 const unique=[...byDie.values()].filter(group=>group.length===1).map(group=>group[0]).sort((a,b)=>b.d-a.d);
 return unique.length?[unique[0]]:[];
}
async function autoForced(r){
 let s=r.s;if(s.winner!==null||!s.rolled||s.turn===null||(r.bot&&s.turn===1)||(!r.ids.every(Boolean)&&s.clock?.since==null)){r.forcedKey=null;return false;}
 const p=s.turn;
 if(s.autoConfirmAt!=null){
  if(Date.now()<s.autoConfirmAt+700)return false;
  let old=structuredClone(s),now=Date.now(),finishedAt=s.autoConfirmAt;delete s.autoConfirmAt;
  try{
   if(r.bot)botFinish(r,p);
   else if(s.off[p]===15){botFinish(r,p);if(s.clock)s.clock.since=null;await finishMatch(r,r.users[p],s.points);send(r);await refresh();return true;}
   else{debit(s,finishedAt);end(s);startClock(s,now);s.event={kind:'confirm',p};s.seq++;}
   if(r.bot){await storeBot(r);if(s.winner!==null)await botStatus(r.users[0]);}
   else await query(db.from('games').update({game_state:s,updated_at:new Date().toISOString()}).eq('id',r.code).eq('status','active'));
   send(r);return true;
  }catch(e){r.s=old;throw e;}
 }
 let key=r.code+':'+s.seq+':'+p;
 if(r.forcedEvalKey!==key){r.forcedEvalKey=key;r.forcedEval=forcedMoves(s);}
 let a=r.forcedEval;if(a.length!==1){r.forcedKey=null;return false;}
 if(r.forcedKey!==key){r.forcedKey=key;r.forcedAt=Date.now()+(['roll','opening'].includes(s.event?.kind)?2600:900);return false;}
 if(Date.now()<r.forcedAt)return false;
 let old=structuredClone(s),m=a[0];
 try{
  if(!s.strict)s.history.push({b:[...s.b],bar:[...s.bar],off:[...s.off],dice:[...s.dice],move:m});
  apply(s,p,m);s.event={kind:'move',p,...m};s.seq++;
  if(s.off[p]===15||!s.dice.length||!legal(s).length)s.autoConfirmAt=Date.now();
  if(r.bot)await storeBot(r);else await query(db.from('games').update({game_state:s,updated_at:new Date().toISOString()}).eq('id',r.code).eq('status','active'));
  send(r);return true;
 }catch(e){r.s=old;throw e;}
}
async function autoPass(r){let s=r.s;if(s.autoConfirmAt!=null||!blocked(s)){r.passAt=null;return false;}if(!r.passAt)r.passAt=Date.now()+2600;if(Date.now()<r.passAt)return false;let old=structuredClone(s),p=s.turn,faces=[...s.faces],now=Date.now();try{debit(s,now);end(s);startClock(s,now);s.event={kind:"autoPass",p,faces};s.seq++;await query(db.from("games").update({game_state:s,updated_at:new Date().toISOString()}).eq("id",r.code).eq("status","active"));r.passAt=null;send(r);return true;}catch(e){r.s=old;throw e;}}
async function expire(r){let s=r.s,c=s.clock;if(!c||c.since==null||s.winner!==null||s.turn===null||s.autoConfirmAt!=null)return false;let now=Date.now(),e=elapsed(s,now),p=s.turn;let total=c.total?c.left[p]:Infinity,turn=c.turn||Infinity;if(e<Math.min(total,turn))return false;let old=structuredClone(s);try{if(total<=turn){c.left[p]=0;c.since=null;s.winner=1-p;s.points=s.off[p]>0?1:(s.bar[p]>0||s.b.some((n,i)=>n*(p?-1:1)>0&&(p?i<=5:i>=18)))?3:2;s.event={kind:'timeout',p};s.seq++;await finishMatch(r,r.users[1-p],s.points);}else{if(!s.rolled)rollTurn(s);for(let m of botPlan(s,p,'hard'))apply(s,p,m);debit(s,c.since+turn);if(s.off[p]===15){let l=1-p;s.winner=p;s.points=s.off[l]>0?1:(s.bar[l]>0||s.b.some((n,i)=>n*(l?-1:1)>0&&(p?i>=18:i<=5)))?3:2;c.since=null;s.event={kind:'confirm',p};s.seq++;await finishMatch(r,r.users[p],s.points);send(r);await refresh();return true;}end(s);s.openingWinner=null;s.opening=[null,null];startClock(s,c.since+turn);s.event={kind:'turnTimeout',p};s.seq++;await query(db.from('games').update({game_state:s,updated_at:new Date().toISOString()}).eq('id',r.code).eq('status','active'));}send(r);if(s.winner!==null)await refresh();return true;}catch(e){r.s=old;throw e;}}
let ticking=false;setInterval(()=>{if(ticking)return;ticking=true;serial(async()=>{for(let r of rooms.values()){if(r.bot){if(!await autoRoll(r)&&!await autoForced(r))await botTick(r);continue;}if(!await expire(r)&&!await autoPass(r)&&!await autoForced(r))await autoRoll(r);}}).catch(console.error).finally(()=>ticking=false);},100);
async function recover(){let games=await query(db.from('games').select('*').eq('status','active'));for(let g of games)if(g.game_state?.clock?.since!=null&&!rooms.has(g.id))rooms.set(g.id,{code:g.id,ids:[null,null],tokens:[null,null],users:[g.player_white,g.player_black],s:g.game_state});}serial(async()=>{await recover();for(let t of await tournaments()){if(t.status!=='active')continue;if(!t.current){if(t.mode==='knockout'){TE.init(t);await tSave(t);}else await tNext(t);t=await query(db.from('tournaments').select('*').eq('id',t.id).single());}await ensureTournamentGame(t);for(let m of TE.live(t)){let g=await query(db.from('games').select('*').eq('id',m.id).single());if(g.status==='finished'&&g.game_state.winner!==null)await tAdvance(t.id,g.id,[g.player_white,g.player_black][g.game_state.winner],g.game_state.points);}}}).catch(console.error);
server.listen(process.env.PORT||3000,'0.0.0.0');
