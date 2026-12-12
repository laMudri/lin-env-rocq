From LinEnv Require Import Bwd.
From Equations Require Import Equations.

Inductive sep_unit {A} : bwd A -> Type :=
| mk_sep_unit : sep_unit [].

Record sep_prod {A} {S T : bwd A -> Type} {Ga : bwd A} : Type := mk_sep_prod
  { GaL : bwd A
  ; GaR : bwd A
  ; split_ctx : split Ga GaL GaR
  ; projL : S GaL
  ; projR : T GaR
  }.
Arguments sep_prod {A} S T Ga.
Arguments mk_sep_prod {A S T Ga GaL GaR} split_ctx projL projR.

Definition wand {A} (S T : bwd A -> Type) (GaL : bwd A) : Type :=
  forall GaR Ga, [Ga ~ GaL | GaR] -> S GaR -> T Ga.

Notation "S ** T" := (sep_prod S T)
  (at level 80, right associativity) : function_scope.
Notation "S -* T" := (wand S T)
  (at level 90, right associativity) : function_scope.

Notation "S -.> T" := (fun Ga => S Ga -> T Ga)
  (at level 90, right associativity) : function_scope.
Notation "S >.< T" := (fun Ga => (S Ga * T Ga)%type)
  (at level 80, right associativity) : function_scope.
Notation "∀[ T ]" := (forall Ga, T Ga) : type_scope.

Section definitions.
  Context {A} {S T U S' T' : bwd A -> Type}.

  Definition sep_prod_map
    (f : ∀[ S -.> S' ]) (g : ∀[ T -.> T' ]) :
    ∀[ S ** T -.> S' ** T' ] := fun _ X =>
    match X with
    | mk_sep_prod sp s t => mk_sep_prod sp (f _ s) (g _ t)
    end.

  Definition sep_prod_assoc_lr : ∀[ (S ** T) ** U -.> S ** (T ** U) ] := fun _ X =>
    match X with
    | mk_sep_prod sp0 (mk_sep_prod sp1 s t) u =>
      let 'existT2 _ _ _ sp0' sp1' := split_assoc_lr (existT2 _ _ _ sp0 sp1) in
      mk_sep_prod sp0' s (mk_sep_prod sp1' t u)
    end.

  Definition sep_prod_assoc_rl : ∀[ S ** (T ** U) -.> (S ** T) ** U ].
  Proof.
    intros ? [? ? sp0 s [? ? sp1 t u]].
    pose proof split_assoc_rl (existT2 _ _ _ sp0 sp1) as [? sp0' sp1'].
    repeat (eassumption || econstructor).
  Defined.

  Definition sep_prod_identity_l_fwd : ∀[ sep_unit ** T -.> T ].
  Proof.
    intros ? [? ? sp un t].
    dependent elimination un.
    pose proof split_identity_l_fwd sp as qs.
    rewrite (pw_eq qs).
    exact t.
  Defined.

  Definition sep_prod_identity_l_bwd : ∀[ T -.> sep_unit ** T ].
  Proof.
    intros ? t.
    pose proof split_identity_l_bwd (pw_refl (@eq_refl _) Ga) as sp.
    econstructor; try eassumption.
    econstructor.
  Defined.

  Definition sep_prod_identity_r_fwd : ∀[ T ** sep_unit -.> T ].
  Proof.
    intros ? [? ? sp t un].
    dependent elimination un.
    pose proof split_identity_r_fwd sp as qs.
    rewrite (pw_eq qs).
    exact t.
  Defined.

  Definition sep_prod_identity_r_bwd : ∀[ T -.> T ** sep_unit ].
  Proof.
    intros ? t.
    pose proof split_identity_r_bwd (pw_refl (@eq_refl _) Ga) as sp.
    econstructor; try eassumption.
    econstructor.
  Defined.

  Definition sep_prod_comm : ∀[ S ** T -.> T ** S ] := fun _ X =>
    match X with
    | mk_sep_prod sp s t => mk_sep_prod (split_comm sp) t s
    end.

  Definition sep_prod_curry (f : ∀[ S ** T -.> U ]) : ∀[ S -.> T -* U ] :=
    fun _ s _ _ sp t => f _ (mk_sep_prod sp s t).

  Definition sep_prod_uncurry (f : ∀[ S -.> T -* U ]) : ∀[ S ** T -.> U ] :=
    fun _ st => match st with
    | mk_sep_prod sp s t => f _ s _ _ sp t
    end.

End definitions.

Definition sep_prod_app {A} {S T : bwd A -> Type} :
  ∀[ (S -* T) ** S -.> T ] :=
  sep_prod_uncurry (fun _ x => x).
Arguments sep_prod_app {A S T} Ga _ &.
