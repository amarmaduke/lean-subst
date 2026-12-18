import Examples.SystemFOmega.Typing
import Examples.SystemFOmega.Model
open LeanSubst

namespace SystemFOmega

def SemSet := List Kind -> List Ty -> Ty -> Term -> Prop
def SemRel := List Kind -> List Ty -> Ty -> Term -> Term -> Prop
abbrev SemFam := (K : Kind) -> K.Fn SemSet

instance : Inhabited SemSet where
  default := λ _ _ _ _ => True

def Kripke (S : SemSet) : SemSet
| Δ1, Γ1, A, t => ∀ {r1 r2 Δ2 Γ2}, (Δ1; Γ1) -⟨r1, r2⟩> (Δ2; Γ2) -> S Δ2 Γ2 A⟨r1⟩ t⟨r2, r1⟩

mutual
  inductive SnNor : SemSet -> SemSet
  | lam {S1 S2 Δ Γ A B t} :
    Kripke S1 Δ Γ (A -:> B) (λ[A] t) ->
    SnNor S2 Δ (A::Γ) B t ->
    SnNor S1 Δ Γ (A -:> B) (λ[A] t)
  | tlam {S1 S2 Δ Γ K P t} :
    Kripke S1 Δ Γ (∀[K] P) (Λ[K] t) ->
    SnNor S2 (K::Δ) Γ⟨.add Ty 1⟩ P t ->
    SnNor S1 Δ Γ (∀[K] P) (Λ[K] t)
  | neu {S Δ Γ A t} : SnNeu S Δ Γ A t -> SnNor S Δ Γ A t
  | red {S Δ Γ A t t'} :
    SnRed S Δ Γ A t t' ->
    SnNor S Δ Γ A t' ->
    SnNor S Δ Γ A t
  | conv {S Δ Γ A B t} :
    Δ ⊢ A ≡ B : ★ ->
    SnNor S Δ Γ A t ->
    SnNor S Δ Γ B t

  inductive SnNeu : SemSet -> SemSet
  | var {S Δ Γ A x} :
    Γ[x]? = some A ->
    SnNeu S Δ Γ A #x
  | app {S1 S2 S3 Δ Γ A B f a} :
    SnNeu S1 Δ Γ (A -:> B) f ->
    SnNor S2 Δ Γ A a ->
    SnNeu S3 Δ Γ B (f `• a)
  | tapp {S1 S2 Δ Γ K P P' f A} :
    SnNeu S1 Δ Γ (∀[K] P) f ->
    P' = P[su A .: 𝐬0] ->
    SnNeu S2 Δ Γ P' (f •[A])
  | conv {S Δ Γ A B t} :
    Δ ⊢ A ≡ B : ★ ->
    SnNeu S Δ Γ A t ->
    SnNeu S Δ Γ B t

  inductive SnRed : SemSet -> SemRel
  | beta {S1 S2 Δ Γ A B b t} :
    SnNor S1 Δ Γ A t ->
    SnRed S2 Δ Γ B ((λ[A] b) `• t) b[su t .: 𝐬0, .id Ty]
  | tbeta {S Δ Γ K P b t} :
    SnRed S Δ Γ P ((Λ[K] b) •[t]) b[.id Term, su t .: 𝐬0]
  | step_app {S1 S2 Δ Γ A B f a f'} :
    SnRed S1 Δ Γ (A -:> B) f f' ->
    SnRed S2 Δ Γ B (f `• a) (f' `• a)
  | step_tapp {S1 S2 Δ Γ K P P' f A f'} :
    SnRed S1 Δ Γ (∀[K] P) f f' ->
    P' = P[su A .: 𝐬0] ->
    SnRed S2 Δ Γ P' (f •[A]) (f' •[A])
  | conv {S Δ Γ A B t} :
    Δ ⊢ A ≡ B : ★ ->
    SnRed S Δ Γ A t t' ->
    SnRed S Δ Γ B t t'
end

mutual
  theorem SnNor.rename {S Δ1 Δ2 Γ1 Γ2 A t r1 r2} (m : (Δ1; Γ1) -⟨r1, r2⟩> (Δ2; Γ2))
    : SnNor S Δ1 Γ1 A t -> SnNor S Δ2 Γ2 A⟨r1⟩ t⟨r2, r1⟩
  | _ => sorry
  -- | .lam j1 j2 => .lam (λ m' => j1 (m.comp m') %simp) (j2.rename $ m.lift [_])
  -- | .tlam j1 j2 => .tlam (λ m' => j1 (m.comp m') %simp) (j2.rename $ m.lift_ty 1)
  -- | .neu j => .neu $ j.rename m
  -- | .red j1 j2 => .red (j1.rename m) (j2.rename m)

  theorem SnNeu.rename {S Δ1 Δ2 Γ1 Γ2 A t r1 r2} (m : (Δ1; Γ1) -⟨r1, r2⟩> (Δ2; Γ2))
    : SnNeu S Δ1 Γ1 A t -> SnNeu S Δ2 Γ2 A⟨r1⟩ t⟨r2, r1⟩
  | .var h => .var (m.act h)
  | .app j1 j2 => .app (j1.rename m) (j2.rename m)
  | .tapp j e => .tapp (j.rename m) (by simp [e])
  | .conv j1 j2 => sorry

  theorem SnRed.rename {S Δ1 Δ2 Γ1 Γ2 A t r1 r2} (m : (Δ1; Γ1) -⟨r1, r2⟩> (Δ2; Γ2))
    : SnRed S Δ1 Γ1 A t t' -> SnRed S Δ2 Γ2 A⟨r1⟩ t⟨r2, r1⟩ t'⟨r2, r1⟩
  := sorry
end

-- mutual
--   theorem SnNor.conv {S Δ Γ A B t} (e : A =β= B) : SnNor S Δ Γ A t -> SnNor S Δ Γ B t
--   | .lam (S2 := S2) (A := U) (B := V) (A' := A') (t := t) j1 j2 =>
--     have ⟨U', V', e1, e2, e3⟩ := Ty.Conv.arrow_inv e
--     have e4 : U -:> V =β= U' -:> V' := sorry
--     --have lem := j1.conv e4
--     have lem := @SnNor.lam S S2 Δ Γ U' A' V' t (j1.conv e4) sorry
--     lem %simp [e1]
--   | .tlam j1 j2 => sorry --.tlam j1 (j2.conv e)
--   | .neu j => .neu $ j.conv e
--   | .red j1 j2 => .red (j1.conv e) (j2.conv e)

--   theorem SnNeu.conv {S Δ Γ A B t} (e : A =β= B) : SnNeu S Δ Γ A t -> SnNeu S Δ Γ B t
--   | .var h => sorry
--   | .app j1 j2 => sorry
--   | .tapp j e => sorry

--   theorem SnRed.conv {S Δ Γ A B t t'} (e : A =β= B)
--     : SnRed S Δ Γ A t t' -> SnRed S Δ Γ B t t'
--   | .beta j => .beta $ j.conv $ .refl
--   | .tbeta => .tbeta
--   | .step_app j => sorry --.step_app $ j.conv sorry
--   | .step_tapp j e' => sorry --.step_tapp (j.conv e) e'
-- end

@[simp]
instance : Model SemSet where
  Arrow A B := fun
    | Δ, Γ, A' -:> B', λ[_] t =>
      ∀ (a : Action Term), SnNor A Δ Γ A' a -> SnNor B Δ Γ B' t[a .: 𝐬0, .id Ty]
    | _, _, _, _ => False
  All P := fun
    | Δ, Γ, ∀[_] P', Λ[_] t =>
      ∀ A a, SnNor (P A) Δ Γ P'[a .: .id Ty] t[.id Term, a .: 𝐬0]
    | _, _, _, _ => False

structure SemSubst
  (Δ1 Δ2 : List Kind) (Γ1 Γ2 : List Ty)
  (ξ : Nat -> SemFam) (σ : Subst Term) (τ : Subst Ty)
where
  act_ty : ∀ {i} {K : Kind}, Δ1[i]? = some K -> Δ2 ⊢ τ.act i : K
  act : ∀ {i} {T : Ty}, Γ1[i]? = some T -> Δ1 ⊢ T : ★ -> SnNor (⟦Δ1 ⊢m T : ★⟧ ξ) Δ2 Γ2 T[τ] (σ.act i)

notation:62 "(" Δ1 "; " Γ1 ")" " -⟦" τ ", " σ "; " ξ "⟧> "  "(" Δ2:62 "; " Γ2:62 ")" =>
  SemSubst Δ1 Δ2 Γ1 Γ2 ξ σ τ

@[simp]
def SemTyping (Δ : List Kind) (Γ : List Ty) (t : Term) (A : Ty) :=
  ∀ {σ τ ξ Δ' Γ'}, (Δ; Γ) -⟦τ,σ;ξ⟧> (Δ';Γ') -> SnNor (⟦Δ ⊢m A : ★⟧ ξ) Δ' Γ' A[τ] t[σ, τ]

notation:60 Δ:60 "&" Γ:60 " ⊨ " t:60 " : " A:60 => SemTyping Δ Γ t A

theorem SemSubst.cons {ξ σ} {τ : Subst Ty} A (a : Action Term)
  (h : SnNor (⟦Δ1 ⊢m A : ★ ⟧ ξ) Δ2 Γ2 A[τ] a) (m : (Δ1; Γ1) -⟦τ, σ; ξ⟧> (Δ2; Γ2))
  : (Δ1; A::Γ1) -⟦τ, a .: σ; ξ⟧> (Δ2; Γ2)
:= sorry

theorem SemSubst.cons_ty {Δ1 Δ2 Γ1 Γ2 σ τ ξ} K A (a : Action Ty)  (m : (Δ1; Γ1) -⟦τ, σ; ξ⟧> (Δ2; Γ2))
  : (K::Δ1; Γ1⟨.add Ty 1⟩) -⟦a .: τ, σ; A .: ξ⟧> (Δ2; Γ2)
:= sorry

theorem SemSubst.lift {Δ1 Δ2 Γ1 Γ2 σ τ ξ} (m : (Δ1; Γ1) -⟦τ, σ; ξ⟧> (Δ2; Γ2)) A
  : (Δ1; A::Γ1) -⟦τ, σ.lift [Ty]; ξ⟧> (Δ2; A[τ]::Γ2)
:= sorry
  -- ⟨λ {i T} h =>
  --   match i with
  --   | 0 => .neu $ .var (by simp_all)
  --   | i + 1 => (m.act h).rename (.add Δ [A[τ]]) %simp⟩

theorem SemSubst.lift_ty {Δ1 Δ2 Γ1 Γ2 σ τ ξ} (m : (Δ1; Γ1) -⟦τ, σ; ξ⟧> (Δ2; Γ2)) K d
  : (K::Δ1; Γ1⟨.add Ty 1⟩) -⟦τ.lift, σ >> ·⟨.id Term, .add Ty 1⟩; d .: ξ⟧> (K::Δ2; Γ2⟨.add Ty 1⟩)
:= sorry

theorem SemSubst.rename {Δ1 Δ2 Δ3 Γ1 Γ2 Γ3 σ τ ξ r1 r2}
  (m1 : (Δ1; Γ1) -⟦τ, σ; ξ⟧> (Δ2; Γ2)) (m2 : (Δ2; Γ2) -⟨r1, r2⟩> (Δ3; Γ3))
  : (Δ1; Γ1) -⟦τ >> ·⟨r1⟩, σ >> ·⟨r2, r1⟩; ξ⟧> (Δ3; Γ3)
:= sorry --⟨sorry, λ {i T} h => (m1.act h).rename m2 %simp⟩

theorem SnNor.app {S Δ1 Δ2 Γ T A B} {A' B' : Ty} {ξ f a}
  (e1 : S = ⟦Δ1 ⊢m A -:> B : ★⟧ ξ) (e2 : Δ2 ⊢ T ≡ A' -:> B' : ★)
  (j : SnNor (⟦Δ1 ⊢m A : ★⟧ ξ) Δ2 Γ A' a)
  : SnNor S Δ2 Γ T f -> SnNor (⟦Δ1 ⊢m B : ★⟧ ξ) Δ2 Γ B' (f `• a)
| .lam (A := C) (B := D) (t := t) j1 j2 =>
  have e3 : Δ2 ⊢ C ≡ A' : ★ ∧ Δ2 ⊢ D ≡ B' : ★ := by sorry
  have j3' {a : Action Term} (ja : SnNor (⟦Δ1 ⊢m A : ★⟧ ξ) Δ2 Γ A' a)
    : SnNor (⟦Δ1 ⊢m B : ★⟧ ξ) Δ2 Γ B' t[a .: .id Term, .id Ty]
  := by
    simp_all [Kripke, Model.Arrow]
    have lem := j1 (.id Δ2 Γ) a (ja.conv e3.1.sym %simp)
    exact (lem.conv (e3.2 %simp))
  .red (.beta (S1 := ⟦Δ1 ⊢m A : ★⟧ ξ) $ j.conv e3.1.sym) (j3' j)
| .tlam j1 j2 => sorry
| .neu j1 => .neu (.app (j1.conv e2) j)
| .red j1 j2 => .red (.step_app $ j1.conv e2) (app e1 e2 j j2)
| .conv j1 j2 => app e1 sorry j j2

theorem SnNor.tapp {S Δ1 Δ2 Γ K T P P' A A' ξ f} (h1 : Δ1 ⊢ A : K) (h2 : Δ2 ⊢ A' : K)
  (e1 : S = ⟦Δ1 ⊢m ∀[K] P : ★⟧ ξ) (e2 : Δ2 ⊢ T ≡ ∀[K] P' : ★)
  : SnNor S Δ2 Γ T f -> SnNor (⟦Δ1 ⊢m P[su A .: 𝐬0] : ★⟧ ξ) Δ2 Γ P'[su A' .: 𝐬0] (f •[A'])
| .lam j1 j2 => sorry
| .tlam (K := K') (P := Q) j1 j2 =>
  have e3 : K' = K ∧ K'::Δ2 ⊢ Q ≡ P' : ★ := sorry
  have lem := j1 (.id Δ2 Γ)
  .red .tbeta (by {
    rw [e1] at lem; simp [Model.All] at lem
    rw [Model.beta h1]
    replace lem := lem (⟦Δ1 ⊢m A : ·⟧ ξ) (su A')

    --rw [<-Model.beta] at lem
    apply SnNor.conv _ lem
    sorry
    -- exact lem
  })
| .neu j => .neu (.tapp (j.conv e2) rfl)
| .red j1 j2 => .red (.step_tapp (j1.conv e2) rfl) (tapp h1 h2 e1 e2 j2)
| .conv j1 j2 => tapp h1 h2 e1 sorry j2

theorem Typing.fundamental {Δ Γ t A} : Δ&Γ ⊢ t : A -> Δ&Γ ⊨ t : A
| var j1 j2, σ, ξ, Δ', Γ', τ, m => m.act j1 j2
| lam (A := A') (B := B) (t := t) j1 j2, σ, τ, ξ, Δ', Γ', m =>
  have lem : Kripke (⟦Δ ⊢m A' -:> B : ★⟧ ξ) Δ' Γ' (A' -:> B)[τ] (λ[A'] t)[σ, τ] :=
    λ {r1 r2 Δ3 Γ3} mr {C} c =>
    j2.fundamental ((m.rename mr).cons A' C (c %simp)) %norm_subst %simp
  .lam lem (j2.fundamental (m.lift A') %simp)
| app j1 j2, σ, τ, ξ, Δ', Γ', m => SnNor.app rfl sorry (j2.fundamental m) (j1.fundamental m)
| tlam (K := K) (P := P) (t := t) j, σ, τ, ξ, Δ', Γ', m =>
  have lem : Kripke (⟦Δ ⊢m ∀[K] P : ★⟧ ξ) Δ' Γ' (∀[K] P)[τ] (Λ[K] t)[σ, τ] :=
    λ {r1 r2 Δ3 Γ3} mr {C} c =>
    j.fundamental ((m.rename mr).cons_ty K C c) %norm_subst %simp
  .tlam lem (j.fundamental (m.lift_ty K (ξ 0)) %simp)
| tapp j1 j2 e, σ, τ, ξ, Δ', Γ', m =>
  sorry --SnNor.tapp j2 sorry rfl sorry (j1.fundamental m) %simp [e]
| conv j1 j2, σ, τ, ξ, Δ', Γ', m =>
  have j1' := j1.fundamental m
  sorry

mutual
  theorem SnNor.consistency {S Δ Γ T t x} (e1 : Γ = []) (e2 : Δ ⊢ T ≡ t#x : ★) : ¬ SnNor S Δ Γ T t
  | .lam j1 j2 => by sorry
  | .tlam j1 j2 => sorry
  | .neu j => j.consistency e1
  | .red j1 j2 => j2.consistency e1 e2
  | .conv j1 j2 => j2.consistency e1 (j1.trans e2)

  theorem SnNeu.consistency {S Δ Γ T t} (e : Γ = []) : ¬ SnNeu S Δ Γ T t
  | .var j => by simp_all
  | .app j _ | .tapp j _ => j.consistency e
  | .conv j1 j2 => j2.consistency e
end

theorem SnNor.consistency_all {S Δ Γ T t} (e1 : Γ = []) (e2 : Δ ⊢ T ≡ ∀[★] t#0 : ★) : ¬ SnNor S Δ Γ T t
| .lam j1 j2 => sorry
| .tlam j1 j2 => j2.consistency (x := 0) (by simp [e1]) (by sorry)
| .neu j => j.consistency e1
| .red j1 j2 => j2.consistency_all e1 e2
| .conv j1 j2 => j2.consistency_all e1 (j1.trans e2)

-- theorem Typing.consistency {Δ t} : ¬ (Δ&[] ⊢ t : ∀[★] t#0) :=
--   --have ξ : Nat -> SemFam := λ _ _ _ _ _ => sorry
--   λ j => SnNor.consistency_all rfl rfl (j.fundamental sorry)

end SystemFOmega
