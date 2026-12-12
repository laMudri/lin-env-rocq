Set Implicit Arguments.

From Stdlib Require Import List.
From Equations Require Import Equations.
From LinEnv Require Import Bwd Connectives.


Inductive ty : Type :=
| base
| arr (A B : ty).

Infix "-o" := arr (at level 30, right associativity).

Notation ctx := (bwd ty).

Reserved Infix "∋" (at level 70, no associativity).
Inductive var {A} : bwd A -> A -> Type :=
| only {x} : [] -, x ∋ x
where "xs ∋ x" := (var xs x) : type_scope.

Reserved Notation "Ga [ J ]=> De" (at level 70, no associativity).
Reserved Notation "-[ J ]=> De" (at level 70, no associativity).
Inductive env (J : ctx -> ty -> Type) (Ga : ctx) : ctx -> Type :=
| env_nil : Ga = nil -> Ga [J]=> []
| env_snoc {De A} :
  ((-[J]=> De ** (fun Ga => J Ga A)) Ga ->  Ga [J]=> De -, A)
where "Ga [ J ]=> De" := (env J Ga De) : type_scope
  and "-[ J ]=> De" := (fun Ga => Ga [J]=> De) : function_scope.

Open Scope bwd.
Open Scope split.

Definition env_empty {J Ga} : { De & Ga [J]=> De & De = []%bwd } -> Ga = []%bwd.
Proof.
  intros [De rh emDe].
  dependent elimination emDe as [eq_refl].
  dependent elimination rh as [env_nil q].
  exact q.
Defined.

Fixpoint env_split_impl {J Ga DeL DeR De}
  (rh : Ga [J]=> De) (spDe : [De ~ DeL | DeR]) :
  (-[J]=> DeL ** -[J]=> DeR) Ga.
Proof.
  case rh as [q|De A [Garh Gaj spGa rh j]].
  - dependent elimination spDe as [[]].
    dependent elimination q.
    repeat econstructor.
  - dependent elimination spDe as [spDe <<|spDe >>];
      pose proof (env_split_impl _ _ _ _ _ rh spDe) as [? ? spGarh rhL rhR].
    * pose proof (split_assoc_rl (existT2 _ _ _ (split_comm spGa) spGarh)) as [? spGa' spGarhLj].
      eexists.
      + exact spGa'.
      + econstructor; esplit.
        -- exact (split_comm spGarhLj).
        -- exact rhL.
        -- exact j.
      + exact rhR.
    * pose proof (split_assoc_lr (existT2 _ _ _ spGa spGarh)) as [? spGa' spGarhRj].
      repeat (econstructor || eassumption).
Defined.

Definition env_split {J Ga DeL DeR} :
  { De & Ga [J]=> De & [De ~ DeL | DeR] } ->
  (-[J]=> DeL ** -[J]=> DeR) Ga := fun X =>
  match X with
  | existT2 _ _ _ rh spDe => env_split_impl rh spDe
  end.

Definition env_id {J} : (forall Ga A, Ga ∋ A -> J Ga A) -> forall Ga, Ga [J]=> Ga.
Proof.
  intros vr Ga.
  induction Ga as [|Ga IH A]; constructor.
  - reflexivity.
  - apply (mk_sep_prod (GaL:=Ga) (GaR:=[] -, A)).
    * exact (split_identity_r_bwd' >>).
    * exact IH.
    * exact (vr _ _ only).
Defined.

Section env_comp.
  Context {J K L : ctx -> ty -> Type}
    (lookup : forall Ga De A, Ga [J]=> De -> K De A -> L Ga A).

  Fixpoint env_comp :
    forall Ga De Ep, Ga [J]=> De -> De [K]=> Ep -> Ga [L]=> Ep.
  Proof.
    intros Ga De Ep rh si.
    case si as [emDe|De' A [? ? spDe si k]]; constructor.
    - exact (env_empty (existT2 _ _ _ rh emDe)).
    - refine (sep_prod_map _ _ _ (env_split (existT2 _ _ _ rh spDe))).
      * exact (fun _ rhL => env_comp _ _ _ rhL si).
      * exact (fun _ rhR => lookup rhR k).
  Defined.

End env_comp.

Definition env_lookup {J Ga De A} (rh : Ga [J]=> De) (v : De ∋ A) : J Ga A.
Proof.
  destruct v; dependent elimination rh as [env_snoc (mk_sep_prod sp rh j)].
  cbn in rh, j.
  rewrite (env_empty (existT2 _ _ _ rh eq_refl)) in sp.
  rewrite (pw_eq (split_identity_l_fwd sp)).
  exact j.
Defined.

Close Scope bwd.
Close Scope split.

Definition box (T : ctx -> Type) Ga := forall Ga', Ga' [var]=> Ga -> T Ga'.
Class Renames (T : ctx -> Type) :=
{ ren {Ga De} : De [var]=> Ga -> T Ga -> T De }.
Notation "'RenamesJ' J" := (forall A, Renames (fun Ga => J Ga A)) (at level 0).

Instance var_Renames : RenamesJ var := fun A => {| ren := fun _ _ => env_lookup |}.

Instance env_Renames {J De} `{ren : RenamesJ J}
  : Renames (-[J]=> De).
Proof.
  constructor.
  intros Ga Ga' rh si.
  eapply env_comp.
  - intros ? ? ?.
    eapply ren.
  - exact rh.
  - exact si.
Defined.

Definition ren_id {Ga} : Ga [var]=> Ga := env_id (fun _ _ v => v) _.
Definition ren_comp {Ga De Ep} (rh : Ga [var]=> De) (si : De [var]=> Ep)
  : Ga [var]=> Ep := ren rh si.

Definition box_counit {T} : ∀[ box T -.> T ] := fun _ b => b _ ren_id.
Definition box_cojoin {T} : ∀[ box T -.> box (box T) ] :=
  fun _ b _ rh _ si => b _ (ren_comp si rh).

Program Instance box_Renames {T} : Renames (box T) :=
{| ren := fun _ _ rh b _ si => box_cojoin b rh si |}.

Reserved Infix "|-" (at level 70, no associativity).
Reserved Notation "|- A" (at level 70).
Inductive term (Ga : ctx) : ty -> Type :=
| term_var {A} : Ga ∋ A -> Ga |- A
| term_lam {A B} : Ga -, A |- B -> Ga |- A -o B
| term_app {A B} : (|- A -o B ** |- A) Ga -> Ga |- B
where "Ga |- A" := (term Ga A) : type_scope
  and "|- A" := (fun Ga => term Ga A) : function_scope.
Arguments term_var {Ga A} v.
Arguments term_lam {Ga A B} M.
Arguments term_app {Ga A B} s.

Section sem.

  Context (V C : ctx -> ty -> Type).
  Notation "V|- A" := (fun Ga => V Ga A) (at level 70) : function_scope.
  Notation "C|- A" := (fun Ga => C Ga A) (at level 70) : function_scope.

  Definition sem_ret_Type := forall A, ∀[ V|- A -.> C|- A ].
  Definition sem_lam_Type := forall A B, ∀[ box (V|- A -* C|- B) -.> C|- A -o B ].
  Definition sem_app_Type := forall A B, ∀[ (C|- A -o B ** C|- A) -.> C|- B ].

End sem.

Record sem {V C : ctx -> ty -> Type} : Type := mkSem
{ sem_ret : sem_ret_Type V C
; sem_lam : sem_lam_Type V C
; sem_app : sem_app_Type C
}.
Arguments sem V C : clear implicits.

Section trav.
  Context {V C} `{RenamesJ V} (K : sem V C).

  Fixpoint trav {Ga De A} (rh : Ga [V]=> De) (M : De |- A) : C Ga A.
  Proof.
    case M as [? v|A B M|A B [? ? spDe M N]].
    - eapply K.(sem_ret).
      exact (env_lookup rh v).
    - eapply K.(sem_lam).
      intros ? si ? ? sp v.
      eapply trav.
      * exact (env_snoc (mk_sep_prod sp (ren si rh) v)).
      * exact M.
    - refine (K.(sem_app) _ _
                  (sep_prod_map _ _ _
                     (env_split (existT2 _ _ _ rh spDe)))).
      * exact (fun _ rhM => trav _ _ _ rhM M).
      * exact (fun _ rhN => trav _ _ _ rhN N).
  Defined.

End trav.

Record syntactic_sem {V : ctx -> ty -> Type} : Type := mk_syntactic_sem
{ syn_ret : sem_ret_Type V term
; syn_var : sem_ret_Type var V
}.
Arguments syntactic_sem V : clear implicits.

Program Definition sem_of_syntactic {V} (K : syntactic_sem V) : sem V term :=
{| sem_ret := K.(syn_ret)
 ; sem_lam := fun _ _ _ b => term_lam _
 ; sem_app := fun _ _ _ => term_app
|}.
Next Obligation.
  eapply b.
  - exact ren_id.
  - exact (split_identity_r_bwd' >>)%split.
  - eapply K.(syn_var).
    constructor.
Defined.

Definition ren_syn : syntactic_sem var :=
  {| syn_ret := fun _ _ v => term_var v
   ; syn_var := fun _ _ v => v
  |}.
Definition ren_sem : sem var term := sem_of_syntactic ren_syn.
Instance term_renames {A} : Renames (|- A) :=
  {| ren := fun _ _ => trav ren_sem |}.


Inductive ne_nf := ne | nf.

Reserved Infix "|-ne" (at level 70, no associativity).
Reserved Infix "|-nf" (at level 70, no associativity).
Reserved Notation "|-ne A" (at level 70).
Reserved Notation "|-nf A" (at level 70).
Inductive n_term (Ga : ctx) : ty -> ne_nf -> Type :=
| ne_term_var {A} : Ga ∋ A -> Ga |-ne A
| nf_term_emb {A} : Ga |-ne A -> Ga |-nf A
| nf_term_lam {A B} : Ga -, A |-nf B -> Ga |-nf A -o B
| ne_term_app {A B} : (|-ne A -o B ** |-nf A) Ga -> Ga |-ne B
where "Ga |-ne A" := (n_term Ga A ne) : type_scope
  and "Ga |-nf A" := (n_term Ga A nf) : type_scope
  and "|-ne A" := (fun Ga => n_term Ga A ne) : function_scope
  and "|-nf A" := (fun Ga => n_term Ga A nf) : function_scope.
Arguments ne_term_var {Ga A} v.
Arguments nf_term_emb {Ga A} M.
Arguments nf_term_lam {Ga A B} M.
Arguments ne_term_app {Ga A B} s.

Fixpoint ren_n_term {Ga De A f} (rh : Ga [var]=> De) (M : n_term De A f)
  : n_term Ga A f.
Proof.
  destruct M.
  - exact (ne_term_var (env_lookup rh v)).
  - exact (nf_term_emb (ren_n_term _ _ _ _ rh M)).
  - refine (nf_term_lam (ren_n_term _ _ _ _ _ M)).
    econstructor.
    eexists.
    * exact (split_identity_r_bwd' >>)%split.
    * exact rh.
    * constructor.
  - destruct s as [? ? sp M N].
    refine (ne_term_app (sep_prod_map _ _ _ (env_split (existT2 _ _ _ rh sp)))).
    * exact (fun _ rhM => ren_n_term _ _ _ _ rhM M).
    * exact (fun _ rhN => ren_n_term _ _ _ _ rhN N).
Defined.

Instance n_term_Renames {A f} : Renames (fun Ga => n_term Ga A f) :=
{| ren := fun _ _ => ren_n_term |}.


Reserved Notation "Ga |= A" (at level 70, no associativity).
Reserved Notation "|= A" (at level 70, no associativity).
Fixpoint nbe_model (Ga : ctx) (A : ty) : Type :=
  match A with
  | base => Ga |-ne base
  | A -o B => box (|= A -* |= B) Ga
  end
where "Ga |= A" := (nbe_model Ga A) : type_scope
  and "|= A" := (fun Ga => nbe_model Ga A) : function_scope.

Instance nbe_model_Renames : RenamesJ nbe_model.
Proof.
  split.
  intros Ga De rh m.
  destruct A; cbn; exact (ren rh m).
Defined.


Fixpoint reify {Ga A} (m : Ga |= A) : Ga |-nf A
    with reflect {Ga A} (M : Ga |-ne A) : Ga |= A.
Proof.
  - destruct A; cbn in m.
    * exact (nf_term_emb m).
    * eapply nf_term_lam.
      eapply reify.
      eapply m.
      + exact ren_id.
      + exact (split_identity_r_bwd' >>)%split.
      + eapply reflect.
        eapply ne_term_var.
        constructor.
  - destruct A; cbn.
    * exact M.
    * intros ? rh ? ? sp n.
      eapply reflect.
      refine (ne_term_app (mk_sep_prod sp _ _)).
      + exact (ren rh M).
      + eapply reify.
        exact n.
Defined.

Definition nbe_sem : sem nbe_model nbe_model.
Proof.
  split; hnf; try tauto.
  intros ? ? ? s.
  exact (sep_prod_app _ (sep_prod_map box_counit (fun _ n => n) _ s)).
Defined.

Definition eval {Ga De A} (rh : Ga [nbe_model]=> De) (M : De |- A) : Ga |= A :=
  trav nbe_sem rh M.

Definition nbe_env_id {Ga} : Ga [nbe_model]=> Ga :=
  env_id (fun _ _ v => reflect (ne_term_var v)) _.

Definition eval_id {Ga A} (M : Ga |- A) : Ga |= A := eval nbe_env_id M.

Definition nbe {Ga A} (M : Ga |- A) : Ga |-nf A := reify (eval_id M).
