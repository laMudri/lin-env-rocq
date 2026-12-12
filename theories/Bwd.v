Set Implicit Arguments.

From Equations Require Import Equations.

Inductive bwd {A : Type} : Type :=
| nil : bwd
| snoc : bwd -> A -> bwd.
Arguments bwd A : clear implicits.
Derive NoConfusion for bwd.

Declare Scope bwd_scope.
Delimit Scope bwd_scope with bwd.
Bind Scope bwd_scope with bwd.

Infix "-," := snoc (at level 50, left associativity) : bwd_scope.
Notation "[]" := nil : bwd_scope.


Inductive split {A} : forall (xs ys zs : bwd A), Type :=
| split_nil : split [] [] []
| split_left : forall {xs ys zs x}, split xs ys zs -> split (xs -, x) (ys -, x) zs
| split_right : forall {xs ys zs x}, split xs ys zs -> split (xs -, x) ys (zs -, x).

Declare Scope split_scope.
Delimit Scope split_scope with split.
Bind Scope split_scope with split.

Notation "[]" := split_nil : split_scope.
Notation "sp <<" := (split_left sp)
  (at level 50, left associativity) : split_scope.
Notation "sp >>" := (split_right sp)
  (at level 50, left associativity) : split_scope.
Notation "[ xs ~ ys | zs ]" := (split xs ys zs) (at level 100) : type_scope.


Example my_bwd : bwd nat := [] -, 3 -, 42 -, 18.
Example my_split : [my_bwd ~ _ | _] := [] << >> <<.


Inductive pw {A B : Type} {R : A -> B -> Type} : bwd A -> bwd B -> Type :=
| pw_nil : pw [] []
| pw_snoc : forall {xs ys x y}, pw xs ys -> R x y -> pw (xs -, x) (ys -, y).
Arguments pw {A B} R xs ys.

Declare Scope pw_scope.
Delimit Scope pw_scope with pw.
Bind Scope pw_scope with pw.

Infix "-," := pw_snoc (at level 50, left associativity) : pw_scope.
Notation "[]" := pw_nil : pw_scope.

Notation "xs ~~ ys" := (pw eq xs ys)
  (at level 70, no associativity) : type_scope.


Definition pw_refl {A} {R : A -> A -> Type} (f : forall x, R x x) xs : pw R xs xs.
Proof.
  induction xs as [|xs IH x]; constructor.
  - exact IH.
  - apply f.
Defined.

Lemma pw_eq {A} {xs ys : bwd A} (qs : xs ~~ ys) : xs = ys.
Proof.
  induction qs as [|? ? ? ? qs -> ->]; reflexivity.
Qed.

Fixpoint split_identity_l_fwd {A} {xs ys : bwd A} : [xs ~ [] | ys] -> xs ~~ ys.
Proof.
  intro sp.
  Open Scope split.
  dependent elimination sp as [[]|sp >>]; repeat constructor.
  Close Scope split.
  eapply split_identity_l_fwd.
  assumption.
Defined.

Fixpoint split_identity_l_bwd {A} {xs ys : bwd A} : xs ~~ ys -> [xs ~ [] | ys].
Proof.
  intro qs.
  Open Scope pw.
  dependent elimination qs as [[]|qs -, eq_refl]; constructor.
  Close Scope pw.
  eapply split_identity_l_bwd.
  assumption.
Defined.

Fixpoint split_identity_r_fwd {A} {xs ys : bwd A} : [xs ~ ys | []] -> xs ~~ ys.
Proof.
  intro sp.
  Open Scope split.
  dependent elimination sp as [[]|sp <<]; repeat constructor.
  Close Scope split.
  eapply split_identity_r_fwd.
  assumption.
Defined.

Fixpoint split_identity_r_bwd {A} {xs ys : bwd A} : xs ~~ ys -> [xs ~ ys | []].
Proof.
  intro qs.
  Open Scope pw.
  dependent elimination qs as [[]|qs -, eq_refl]; constructor.
  Close Scope pw.
  eapply split_identity_r_bwd.
  assumption.
Defined.

Definition split_identity_l_bwd' {A} {xs : bwd A} : [xs ~ [] | xs] :=
  split_identity_l_bwd (pw_refl (@eq_refl _) _).
Definition split_identity_r_bwd' {A} {xs : bwd A} : [xs ~ xs | []] :=
  split_identity_r_bwd (pw_refl (@eq_refl _) _).

Fixpoint split_assoc_lr_impl {A} {xyzs xs ys zs xys : bwd A}
  (sp0 : [xyzs ~ xys | zs]) (sp1 : [xys ~ xs | ys]) :
  {yzs & [xyzs ~ xs | yzs] & [yzs ~ ys | zs]}.
Proof.
  Open Scope split.
  dependent elimination sp0 as [[]|sp0 <<|sp0 >>];
    [ dependent elimination sp1 as [[]]
    | dependent elimination sp1 as [sp1 <<|sp1 >>]
    |
    ].
  1: esplit; constructor.
  all: pose proof (split_assoc_lr_impl _ _ _ _ _ _ sp0 sp1) as [yzs sp0' sp1'].
  all: esplit; try constructor; eassumption.
  Close Scope split.
Defined.

Definition split_assoc_lr {A} {xyzs xs ys zs : bwd A}
  (pack : {xys & [xyzs ~ xys | zs] & [xys ~ xs | ys]}) :
  {yzs & [xyzs ~ xs | yzs] & [yzs ~ ys | zs]} :=
  match pack with
  | existT2 _ _ _ sp0 sp1 => split_assoc_lr_impl sp0 sp1
  end.

Fixpoint split_assoc_rl_impl {A} {xyzs xs ys zs yzs : bwd A}
  (sp0 : [xyzs ~ xs | yzs]) (sp1 : [yzs ~ ys | zs]) :
  {xys & [xyzs ~ xys | zs] & [xys ~ xs | ys]}.
Proof.
  Open Scope split.
  dependent elimination sp0 as [[]|sp0 <<|sp0 >>];
    [ dependent elimination sp1 as [[]]
    |
    | dependent elimination sp1 as [sp1 <<|sp1 >>]
    ].
  1: esplit; constructor.
  all: pose proof (split_assoc_rl_impl _ _ _ _ _ _ sp0 sp1) as [xys sp0' sp1'].
  all: esplit; try constructor; eassumption.
  Close Scope split.
Defined.

Definition split_assoc_rl {A} {xyzs xs ys zs : bwd A}
  (pack : {yzs & [xyzs ~ xs | yzs] & [yzs ~ ys | zs]}) :
  {xys & [xyzs ~ xys | zs] & [xys ~ xs | ys]} :=
  match pack with
  | existT2 _ _ _ sp0 sp1 => split_assoc_rl_impl sp0 sp1
  end.

Definition split_comm {A} {xs ys zs : bwd A} :
  [xs ~ ys | zs] -> [xs ~ zs | ys].
Proof.
  intro sp.
  induction sp; constructor; assumption.
Defined.

Create HintDb bwd.
Hint Resolve
  split_identity_l_fwd split_identity_l_bwd
  split_identity_r_fwd split_identity_r_bwd
  split_assoc_lr split_assoc_rl split_comm
  : bwd.
