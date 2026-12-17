create table if not exists public.bot_games (
 user_id uuid primary key references public.profiles(id) on delete cascade,
 game_id text not null unique,
 level text not null check (level in ('easy','hard','master')),
 game_state jsonb not null
);
alter table public.bot_games enable row level security;
revoke all on public.bot_games from public, anon, authenticated;
grant select, insert, update, delete on public.bot_games to service_role;
