create table if not exists public.tournaments (id uuid primary key, owner uuid not null, players jsonb not null, mode text not null, target integer not null, strict boolean not null default false, status text not null, "out" jsonb not null default '[]', pairs jsonb not null default '[]', ranking jsonb not null default '[]', current jsonb, created_at timestamptz not null default now(), finished_at timestamptz);
create table if not exists public.tournament_settings (id integer primary key, reset_at timestamptz not null);
alter table public.tournaments enable row level security;
alter table public.tournament_settings enable row level security;
revoke all on public.tournaments, public.tournament_settings from anon, authenticated;
grant all on public.tournaments, public.tournament_settings to service_role;
