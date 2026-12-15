create table if not exists public.bot_results (
 game_id text primary key,
 user_id uuid not null references public.profiles(id) on delete cascade,
 level text not null check (level in ('easy','hard','master')),
 winner smallint not null check (winner in (0,1)),
 points smallint not null check (points between 1 and 3)
);
create index if not exists bot_results_user_idx on public.bot_results(user_id,level);
alter table public.bot_results enable row level security;
revoke all on public.bot_results from public, anon, authenticated;
grant select, insert, update, delete on public.bot_results to service_role;
