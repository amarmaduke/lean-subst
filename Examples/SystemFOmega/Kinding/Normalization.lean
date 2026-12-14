import Examples.SystemFOmega.Typing
open LeanSubst

namespace SystemFOmega.Kinding

def SemSet := Ty -> Prop
def SemRel := Ty -> Ty -> Prop

instance : Inhabited SemSet where
  default := λ _ => True

def Kripke (S : SemSet) : SemSet
| t => ∀ (r : Ren Ty), S t⟨r⟩

mutual
  inductive SnNor : SemSet -> SemSet where
  | lam {S1 S2 A t} : Kripke S1 (λ[A] t) -> SnNor S2 t -> SnNor S1 (λ[A] t)
  | all {S1 S2 K P} : SnNor S2 P -> SnNor S1 (∀[K] P)
  | arrow {S1 S2 S3 A B} : SnNor S1 A -> SnNor S2 B -> SnNor S3 (A -:> B)
  | neu {S t} : SnNeu S t -> SnNor S t
  | red {S t t'} : SnRed S t t' -> SnNor S t' -> SnNor S t

  inductive SnNeu : SemSet -> SemSet
  | var {S x} : SnNeu S t#x
  | app {S1 S2 S3 f a} : SnNeu S1 f -> SnNor S2 a -> SnNeu S3 (f `• a)

  inductive SnRed : SemSet -> SemRel
  | beta {S1 S2 A b t} : SnNor S1 t -> SnRed S2 ((λ[A] b) `• t) b[su t .: 𝐬0]
  | app_step {S1 S2 f f' a} : SnRed S1 f f' -> SnRed S2 (f `• a) (f' `• a)
  | arrow1 {S1 S2 A A' B} : SnRed S1 A A' -> SnRed S2 (A -:> B) (A' -:> B)
  | arrow2 {S1 S2 A B B'} : SnRed S1 B B' -> SnRed S2 (A -:> B) (A -:> B')
  | all {S1 S2 K P P'} : SnRed S1 P P' -> SnRed S2 (∀[K] P) (∀[K] P')
end

mutual
  def SnNor.rename {S t} (r : Ren Ty) : SnNor S t -> SnNor S t⟨r⟩
  | .lam j1 j2 => sorry
  | .all j => .all (j.rename r.lift)
  | .arrow j1 j2 => sorry
  | .neu j => sorry
  | .red j1 j2 => sorry

  def SnNeu.rename {S t} (r : Ren Ty) : SnNeu S t -> SnNeu S t⟨r⟩ := sorry

  def SnRed.rename {S t t'} (r : Ren Ty) : SnRed S t t' -> SnRed S t⟨r⟩ t'⟨r⟩ := sorry
end

@[simp]
def LR : Kind -> SemSet
-- | ★, t => SnNor default t
| A -:> B, λ[_] t => ∀ {a}, SnNor (LR A) a -> SnNor (LR B) t[su a .: 𝐬0]
| _, _ => False

local notation "⟦ " t " ⟧" => LR t

structure SemSubst (Δ : List Kind) (σ : Subst Ty) where
  act : ∀ {i K}, Δ[i]? = some K -> SnNor ⟦ K ⟧ (σ.act i)

@[simp]
def SemTyping (Δ : List Kind) (A : Ty) (K : Kind) :=
  ∀ {σ}, SemSubst Δ σ -> SnNor ⟦ K ⟧ A[σ]

local notation:60 Γ:60 " ⊨ " t:60 " : " A:60 => SemTyping Γ t A

theorem SemSubst.id Δ : SemSubst Δ (.id Ty) := sorry

theorem SemSubst.lift {Δ σ} (m : SemSubst Δ σ) K : SemSubst (K::Δ) (σ.lift) :=
  ⟨λ {i K} h =>
    match i with
    | 0 => .neu $ .var
    | i + 1 =>
      have lem := m.act h
      by simp; sorry⟩

section
set_option quotPrecheck false in
set_option hygiene false in
local notation "⟦" t "⟧" => fundamental t

theorem fundamental {Δ A K} : Δ ⊢ A : K -> Δ ⊨ A : K
| var j, σ, m => m.act j
| lam (A := A') (B := B) (t := t) j, σ, m =>
  have lem : Kripke ⟦A' -:> B⟧ (λ[A'] t)[σ] := λ r {a} aj =>
    by simp; sorry --⟦tj⟧ (.su aj $ mσ.comp mr) %norm_subst %simp
  .lam lem (⟦j⟧ $ m.lift A')
| app j1 j2, σ, m => sorry
| all (K := K) (P := P) j, σ, m => .all (⟦j⟧ $ m.lift _)
| arrow j1 j2, σ, m => .arrow (⟦j1⟧ m) (⟦j2⟧ m)
end

theorem sn {Δ A K} (j : Δ ⊢ A : K) : SnNor ⟦ K ⟧ A := j.fundamental (.id Δ) %simp

end SystemFOmega.Kinding
