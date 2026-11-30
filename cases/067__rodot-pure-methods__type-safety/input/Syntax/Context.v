Set Implicit Arguments.

Require Import LibExtra SyntaxClasses.

Require Import Vars Types.

Require Import Coq.Sets.Ensembles.

Require Import Coq.Sets.Constructive_sets.

Inductive ctx: Set :=

| ctx_empty

| ctx_push: ctx -> var -> varkind -> typ -> ctx

| ctx_stop: ctx -> ctx

| ctx_hide: ctx -> ctx
.

Notation "G '§' v / vk ~ T" := (ctx_push G v vk T)
  (at level 30, vk at level 20, v at level 20, T at level 20).

Notation "v / vk ~ T" := (ctx_push ctx_empty v vk T)
  (at level 30, vk at level 20, T at level 20).

Notation "G '§ʸ' v ~ T" := (ctx_push G v v_loc T)
  (at level 30, v at level 20, T at level 20).

Notation "G '§ʷ' v ~ T" := (ctx_push G v v_ref T)
  (at level 30, v at level 20, T at level 20).

Notation "G '§ʳ' v ~ T" := (ctx_push G v v_recv T)
  (at level 30, v at level 20, T at level 20).

Notation "G '§ᶻ' v ~ T" := (ctx_push G v v_par T)
  (at level 30, v at level 20, T at level 20).

Notation "G '§ˢ' v ~ T" := (ctx_push G v v_self T)
  (at level 30, v at level 20, T at level 20).

Notation "G '§ˣ' v ~ T" := (ctx_push G v v_let T)
  (at level 30, v at level 20, T at level 20).

Inductive ctx_binds: var -> typ -> ctx -> Prop :=
| ctx_binds_e(v: var)(vk: varkind)(t: typ)(G: ctx):
    ctx_binds v t (ctx_push G v vk t)
| ctx_binds_n(v v2: var)(vk: varkind)(t t2: typ)(G: ctx):
    v <> v2 ->
    ctx_binds v t G ->
    ctx_binds v t (ctx_push G v2 vk t2)
| ctx_binds_hide(v: var)(t: typ)(G: ctx):
    ctx_binds v t G ->
    ctx_binds v t (ctx_hide G)
.

Inductive ctx_vis: ctx -> var -> Prop :=
| ctx_vis_e(v: var)(vk: varkind)(t: typ)(G: ctx):
    ctx_vis (ctx_push G v vk t) v
| ctx_vis_n(v v2: var)(vk: varkind)(t: typ)(G: ctx):
    v <> v2 ->
    ctx_vis G v ->
    ctx_vis (ctx_push G v2 vk t) v
.
