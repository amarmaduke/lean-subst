import Examples.SystemFOmega.Typing
import Examples.SystemFOmega.Kinding
open LeanSubst

namespace SystemFOmega

universe u u1 u2 u3
variable {D : Sort u}

@[simp]
abbrev Kind.Fn (D : Sort u) : Kind -> Sort u
| ★ => D
| A -:> B => A.Fn D -> B.Fn D

@[simp]
def Kind.Fn.default [Inhabited D] : (K : Kind) -> K.Fn D
| ★ => Inhabited.default
| _ -:> B => λ _ => Fn.default B

instance [Inhabited D] : Inhabited ((K : Kind) -> K.Fn D) where
  default := Kind.Fn.default

def Kind.point [Inhabited D] {Q : Kind} (x : Q.Fn D) : (K : Kind) -> K.Fn D := λ K =>
  if e : Q = K then x %simp [e] else .default K

class Model (D : Sort u) [Inhabited D] where
  Arrow : D -> D -> D
  All : (((K : Kind) -> K.Fn D) -> D) -> D

section
set_option quotPrecheck false in
set_option hygiene false in
local notation "⟦ " Δ " ⊢m " t " : " K " ⟧ " ξ:100 => Model.int_ty Δ ξ t K

@[simp]
def Model.int_ty [Inhabited D] [Model D] (Δ : List Kind) (ξ : Nat -> (K : Kind) -> K.Fn D)
  : Ty -> (K : Kind) -> K.Fn D
| t#x, K => ξ x K
| f `• a, B =>
  match infer Δ a with
  | some A => ⟦Δ ⊢m f : A -:> B⟧ ξ $ (⟦Δ ⊢m a : A⟧ ξ)
  | none => Kind.Fn.default B
| λ[_] t, A -:> B => λ a => ⟦A::Δ ⊢m t : B⟧ (Kind.point a .: ξ)
| A -:> B, ★ => Arrow (⟦Δ ⊢m A : ★⟧ ξ) (⟦Δ ⊢m B : ★⟧ ξ)
| ∀[K] P, ★ => All (λ d => ⟦K::Δ ⊢m P : ★⟧ (d .: ξ))
| _, K => Kind.Fn.default K
end

notation "⟦ " Δ " ⊢m " t " : " K " ⟧ " ξ:100 => Model.int_ty Δ ξ t K

@[simp]
def Model.int_subst [Inhabited D] [Model D]
  (Δ : List Kind) (ξ : Nat -> (K : Kind) -> K.Fn D) (σ : Subst Ty)
  : Nat -> (K : Kind) -> K.Fn D
| i, K => ⟦Δ ⊢m σ.act i : K⟧ ξ

notation "⟦ " Δ " ⊢m " σ " ⟧ " ξ:100 => Model.int_subst Δ ξ σ

theorem Model.invariant_cons {Δ} {ξ1 ξ2 : Nat -> (K : Kind) -> K.Fn D} T d
  (h : ∀ {i K}, Δ[i]? = some K -> ξ1 i K = ξ2 i K)
  : ∀ {i K}, (T::Δ)[i]? = some K -> (d .: ξ1) i K = (d .: ξ2) i K
:= λ {i K} h2 => by cases i <;> simp_all

theorem Model.invariant [Inhabited D] [Model D] {Δ K A} {ξ1 ξ2 : Nat -> (K : Kind) -> K.Fn D}
  (h : ∀ {i K}, Δ[i]? = some K -> ξ1 i K = ξ2 i K)
  : Δ ⊢ A : K -> ⟦Δ ⊢m A : K⟧ ξ1 = ⟦Δ ⊢m A : K⟧ ξ2
| .var j => h j
| .lam j => funext λ x => invariant (invariant_cons _ (Kind.point x) h) j
| .app j1 j2 => by simp [infer_complete j2, invariant h j1, invariant h j2]
| .arrow j1 j2 => by simp [invariant h j1, invariant h j2]
| .all (K := K) j => congrArg All (funext λ x => invariant (invariant_cons K x h) j)

@[simp]
theorem Model.compose_cons_sem_ren [Inhabited D] {x : (K : Kind) -> K.Fn D} {r}
  {ξ : Nat -> (K : Kind) -> K.Fn D}
  : (x .: ξ) ∘ (0 .: (r >> Ren.add Ty 1)).act = x .: ξ ∘ r.act
:= by funext i K; cases i <;> simp

theorem Model.rename [Inhabited D] [Model D]
  {Δ1 Δ2 K A r} {ξ : Nat -> (K : Kind) -> K.Fn D} (m : Δ1 -⟨r⟩> Δ2)
  : Δ1 ⊢ A : K -> ⟦ Δ2 ⊢m A⟨r⟩ : K ⟧ ξ = ⟦ Δ1 ⊢m A : K ⟧ (ξ ∘ r.act)
| .var h => by simp
| .lam j => funext λ x => rename (ξ := Kind.point x .: ξ) (m.lift _) j %simp
| .app j1 j2 =>
  have lem1 := infer_complete j2
  have lem2 := infer_complete (j2.rename m)
  by simp [lem1, lem2, rename m j1, rename m j2]
| .arrow j1 j2 => by simp [rename m j1, rename m j2]
| .all j => congrArg All (funext λ x => rename (ξ := x .: ξ) (m.lift _) j %simp)

@[simp]
theorem Model.weaken [Inhabited D] [Model D] {Δ} {A : Ty} {K K'}
  {ξ : Nat -> (K : Kind) -> K.Fn D} (j : Δ ⊢ A : K) (d : (K : Kind) → Kind.Fn D K)
  : ⟦ K'::Δ ⊢m A⟨.add Ty 1⟩ : K ⟧ (d .: ξ) = ⟦ Δ ⊢m A : K ⟧ ξ
:= rename (.succ Δ K') j

-- TODO: cleanup
theorem Model.subst [Inhabited D] [Model D]
  {Δ1 Δ2 K A σ} {ξ : Nat -> (K : Kind) -> K.Fn D} (m : Δ1 -[σ]> Δ2)
  : Δ1 ⊢ A : K -> ⟦ Δ2 ⊢m A[σ] : K ⟧ ξ = ⟦ Δ1 ⊢m A : K ⟧ (⟦Δ2 ⊢m σ⟧ ξ)
| .var h => by simp
| .lam j => funext λ x => sorry --subst (ξ := Kind.point x .: ξ) (m.lift _) j %simp
| .app j1 j2 =>
  have lem1 := infer_complete j2
  have lem2 := infer_complete (j2.subst m)
  by simp [lem1, lem2, subst m j1, subst m j2]
| .arrow j1 j2 => by simp [subst m j1, subst m j2]
| .all (K := K) j => congrArg All (funext λ x => by {
    have lem := subst (ξ := x .: ξ) (m.lift _) j
    simp at lem; simp; rw [lem]
    apply invariant _ j; intro i K' e
    cases i <;> simp_all
    have lem2 := m.act e
    have lem3 := weaken (K' := K) (ξ := ξ) lem2 x
    simp_all
   -- subst (ξ := x .: ξ) (m.lift _) j %simp)
  })

@[simp]
theorem Model.beta [Inhabited D] [Model D]
  {Δ} {A B : Ty} {K K'} {ξ : Nat -> (K : Kind) -> K.Fn D} (j1 : K'::Δ ⊢ A : K) (j2 : Δ ⊢ B : K')
  : ⟦ Δ ⊢m A[su B .: .id Ty] : K ⟧ ξ = ⟦ K'::Δ ⊢m A : K ⟧ ((⟦Δ ⊢m B : · ⟧ ξ) .: ξ)
:=
  have lem : ⟦ Δ ⊢m su B .: 𝐬0(Ty) ⟧ ξ = (⟦Δ ⊢m B : · ⟧ ξ) .: ξ := by
    funext i K; cases i <;> simp
  subst (ξ := ξ) (.cons (a := su B) (.id Δ) j2) j1 %simp [lem]

-- TODO: cleanup beta case
theorem Model.conv [Inhabited D] [Model D] {Δ K A B} {ξ : Nat -> (K : Kind) -> K.Fn D}
  : Δ ⊢ A ≡ B : K -> ⟦Δ ⊢m A : K⟧ ξ = ⟦Δ ⊢m B : K⟧ ξ
| .refl j => rfl
| .sym j => by simp [conv j]
| .trans j1 j2 => by simp [conv j1, conv j2]
| .lam_congr j => funext λ x => conv j
| .app_congr j1 j2 => by
  have lem1 := infer_complete j2.kinded.1
  have lem2 := infer_complete j2.kinded.2
  simp [lem1, lem2, conv j1, conv j2]
| .all_congr j => congrArg All $ funext λ x => conv j
| .arrow_congr j1 j2 => by simp [conv j1, conv j2]
| .beta j1 j2 e => by
  simp [e]
  rw [infer_complete j2, beta j1 j2, invariant _ j1]
  intro i K h
  cases i <;> simp_all; subst h
  simp [Kind.point]

end SystemFOmega
