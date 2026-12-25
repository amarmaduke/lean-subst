import Examples.CC.Term
open LeanSubst

def List.dget? {T} [RenMap T [T]] : List T -> Nat -> Option T
| [], _ => none
| x::_, 0 => x⟨.add T 1⟩
| _::xs, n + 1 => (xs.dget? n)⟨.add T 1⟩

namespace CC

section
set_option quotPrecheck false
set_option hygiene false

-- local notation:59 "⊢ " Γ:59 => Wf Γ
local notation:59 Γ:59 " ⊢ " t:59 " : " A:59 => Typing Γ t A
local notation:59 Γ:59 " ⊢ " t:59 " ≡ " s:59 " : " A:59 => TypingConv Γ t s A

mutual
-- inductive Wf : List Term -> Prop where
-- | nil : Wf []
-- | cons {Γ A} {s : Univ} : Γ ⊢ A : s -> ⊢ Γ -> ⊢ A::Γ

inductive Typing : List Term -> Term -> Term -> Prop where
| ax {Γ} :
  Γ ⊢ ★ : □
| var {Γ A x} {u : Univ} :
  Γ.dget? x = some A ->
  Γ ⊢ A : u ->
  Γ ⊢ #[u] x : A
| lam {Γ A B t} {s : Univ} :
  Γ ⊢ A : s ->
  A::Γ ⊢ t : B ->
  Γ ⊢ λ[A] t : Π[A] B
| app {Γ A B B' f a} :
  Γ ⊢ f : Π[A] B ->
  Γ ⊢ a : A ->
  B' = B[su a .: 𝐬0] ->
  Γ ⊢ f `• a : B'
| pi {Γ A B} {s1 s2 : Univ} :
  Γ ⊢ A : s1 ->
  A::Γ ⊢ B : s2 ->
  Γ ⊢ Π[A] B : s2
| conv {Γ A B t} {s : Univ} :
  Γ ⊢ t : A ->
  Γ ⊢ A ≡ B : s ->
  Γ ⊢ t : B

inductive TypingConv : List Term -> Term -> Term -> Term -> Prop where
| refl {Γ A t} :
  Γ ⊢ t : A ->
  Γ ⊢ t ≡ t : A
| sym {Γ A t s} :
  Γ ⊢ t ≡ s : A ->
  Γ ⊢ s ≡ t : A
| trans {Γ A t s u} :
  Γ ⊢ t ≡ s : A ->
  Γ ⊢ s ≡ u : A ->
  Γ ⊢ t ≡ u : A
| lam_congr {Γ A1 A2 B t1 t2} {s : Univ} :
  Γ ⊢ A1 ≡ A2 : s ->
  A1::Γ ⊢ t1 ≡ t2 : B ->
  Γ ⊢ λ[A1] t1 ≡ λ[A2] t1 : Π[A1] B
| app_congr {Γ A B B' f1 f2 a1 a2} :
  Γ ⊢ f1 ≡ f2 : Π[A] B ->
  Γ ⊢ a1 ≡ a2 : A ->
  B' = B[su a1 .: 𝐬0] ->
  Γ ⊢ f1 `• a1 ≡ f2 `• a2 : B'
| pi_congr {Γ A1 A2 B1 B2} {s1 s2 : Univ} :
  Γ ⊢ A1 ≡ A2 : s1 ->
  A1::Γ ⊢ B1 ≡ B2 : s2 ->
  Γ ⊢ Π[A1] B1 ≡ Π[A2] B2 : s2
| beta {Γ A B a b t} :
  A::Γ ⊢ b : B ->
  Γ ⊢ a : A ->
  t = b[su a .: 𝐬0] ->
  Γ ⊢ (λ[A] b) `• a ≡ t : B
end
end

-- notation:59 "⊢ " Γ:59 => Wf Γ
notation:59 Γ:59 " ⊢ " t:59 " : " A:59 => Typing Γ t A
notation:59 Γ:59 " ⊢ " t:59 " ≡ " s:59 " : " A:59 => TypingConv Γ t s A

structure TypingRen (r : Ren Term) (Γ Δ : List Term) where
  act : ∀ {x T}, Γ.dget? x = some T -> Δ[r.act x]? = some T

notation:62 Γ:62 " -⟨" r "⟩> " Δ:62 => TypingRen r Γ Δ

theorem TypingRen.id Γ : Γ -⟨.id _⟩> Γ := sorry

theorem TypingRen.cons {Γ Δ A r} {x : Nat} (m : Γ -⟨r⟩> Δ) (j : Δ[x]? = some A)
  : A::Γ -⟨x .: r⟩> Δ
:= sorry
-- := ⟨λ {x T} h =>
--   match x with
--   | 0 => by simp_all
--   | _ + 1 => m.act h⟩

theorem TypingRen.comp {Γ Δ Ξ r1 r2} (m1 : Γ -⟨r1⟩> Δ) (m2 : Δ -⟨r2⟩> Ξ)
  : Γ -⟨r1 >> r2⟩> Ξ
:= sorry

theorem TypingRen.succ Γ A : Γ -⟨.add _ 1⟩> A::Γ := sorry
  -- ⟨λ {i T} h =>
  --   match i with
  --   | 0 => by simp [h]
  --   | _ + 1 => by simp_all⟩

theorem TypingRen.add Γ : ∀ As, Γ -⟨.add _ As.length⟩> As ++ Γ
| [] => id _
| A::As => (add Γ As).comp $ succ (As ++ Γ) A %simp

theorem TypingRen.lift {Γ Δ r} (m : Γ -⟨r⟩> Δ) A : A::Γ -⟨r.lift⟩> A::Δ := sorry

structure TypingSubst (σ : Subst Term) (Γ Δ : List Term) where
  act : ∀ {i T} {u : Univ}, Γ.dget? i = some T -> Γ ⊢ T : u -> Δ ⊢ ↑[u] σ.act i : T

notation:62 Γ:62 " -[" σ "]> " Δ:62 => TypingSubst σ Γ Δ

-- theorem TypingSubst.id {Γ} (j : ⊢ Γ) : Γ -[.id _]> Γ := ⟨λ h => .var j h⟩

-- theorem TypingSubst.cons {Γ Δ σ A} {a : Action Term} (m : Γ -[σ]> Δ) (j : Δ ⊢ a : A)
--   : A::Γ -[a .: σ]> Δ
-- := ⟨λ {x T} h =>
--   match x with
--   | 0 => by simp_all
--   | _ + 1 => m.act h⟩

theorem TypingSubst.comp {Γ Δ Ξ σ1 σ2} (m1 : Γ -[σ1]> Δ) (m2 : Δ -[σ2]> Ξ)
  : Γ -[σ1 >> ·[σ2]]> Ξ
:= ⟨λ h => sorry⟩

-- theorem TypingSubst.succ Γ A : Γ -[.add _ 1]> A::Γ :=
--   ⟨λ {i T} h =>
--     match i with
--     | 0 => .var sorry h
--     | _ + 1 => by sorry⟩

-- theorem TypingSubst.add Γ : ∀ As, Γ -[.add _ As.length]> As ++ Γ
-- | [] => id _
-- | A::As => (add Γ As).comp (succ (As ++ Γ) A) %simp

-- theorem TypingSubst.lift {Γ Δ σ} (m : Γ -[σ]> Δ) A : A::Γ -[σ.lift]> A::Δ := sorry



end CC
