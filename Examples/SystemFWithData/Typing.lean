
import Examples.SystemFWithData.Term
open LeanSubst

namespace SystemFWithData

section
set_option quotPrecheck false in
set_option hygiene false in
local notation:60 Γ:60 " ⊢ " t:60 " : " A:60 => Typing Γ t A

inductive Typing : List Ty -> Term -> Ty -> Prop where
| var {Γ x A} :
  Γ[x]? = some A ->
  Γ ⊢ #x : A
| app {Γ A B f a} :
  Γ ⊢ f : A -:> B ->
  Γ ⊢ a : A ->
  Γ ⊢ f `• a : B
| lam {Γ A B t} :
  A::Γ ⊢ t : B ->
  Γ ⊢ λ[A] t : A -:> B
| tapp {Γ P P' A f} :
  Γ ⊢ f : `∀ P ->
  P' = P[su A.:𝐬0] ->
  Γ ⊢ f •[A] : P'
| tlam {Γ P t} :
  Γ⟨.add Ty 1⟩ ⊢ t : P ->
  Γ ⊢ Λ t : `∀ P
end

notation:60 Γ:60 " ⊢ " t:60 " : " A:60 => Typing Γ t A

structure TypingRen (r1 : Ren Term) (r2 : Ren Ty) (Γ Δ : List Ty) where
  act : ∀ {x T}, Γ[x]? = some T -> Δ[r1.act x]? = some T⟨r2⟩

notation:35 Γ:35 " -⟨" r1 "," r2 "⟩> " Δ:35 => TypingRen r1 r2 Γ Δ

theorem TypingRen.id Γ : Γ -⟨.id Term, .id Ty⟩> Γ := ⟨λ j => j %simp⟩

theorem TypingRen.comp {Γ Δ Ξ r1 r2 k1 k2} (m1 : Γ -⟨r1, r2⟩> Δ) (m2 : Δ -⟨k1, k2⟩> Ξ)
  : Γ -⟨r1 >> k1, r2 >> k2⟩> Ξ
:= ⟨λ {x T} h => m2.act (m1.act h) %simp⟩

theorem TypingRen.cons {Γ Δ r1 r2 a A} (m : Γ -⟨r1, r2⟩> Δ) (h : Δ[a]? = some A⟨r2⟩)
  : (A::Γ) -⟨a .: r1, r2⟩> Δ
:= ⟨λ {x T} h =>
  match x with
  | 0 => by simp_all
  | _ + 1 => m.act h⟩

theorem TypingRen.add Γ A : Γ -⟨.add Term A.length, .id Ty⟩> (A ++ Γ) :=
  ⟨λ j => by simp; rw [List.getElem?_append_right (by lia)]; simp [j]⟩

theorem TypingRen.add_ty Γ k : Γ -⟨.id Term, .add Ty k⟩> Γ⟨.add Ty k⟩ := ⟨λ j => by norm_subst [j]⟩

theorem TypingRen.lift {Γ Δ r1 r2} (m : Γ -⟨r1, r2⟩> Δ) (A : List Ty)
  : (A ++ Γ) -⟨r1.lift A.length, r2⟩> (A⟨r2⟩ ++ Δ)
:= ⟨λ {x} _ j =>
    match x.decLt A.length with
    | isTrue h => by
      have h2 : x < A⟨r2⟩.length := by simp [h]
      simp [-Ren.lift, Ren.lift_act_lt h, List.getElem?_append_left h2]
      simp [List.getElem?_append_left h] at j
      norm_subst [j]
    | isFalse h => by
      replace h : x ≥ A.length := by lia
      rw [Ren.lift_act_ge h]
      rw [List.getElem?_append_right (by simp [h])] at *; simp
      exact m.act j⟩

theorem TypingRen.lift_ty {Γ Δ r1 r2} k : Γ -⟨r1, r2⟩> Δ -> Γ⟨.add Ty k⟩ -⟨r1, r2.lift k⟩> Δ⟨.add Ty k⟩
| ⟨act⟩ => ⟨λ {x T} h =>
  have lem := congrArg (λ x => x⟨.sub Ty k⟩) h
  have act := @act x T⟨.sub Ty k⟩ $ lem %simp
  by norm_subst [act, <-h]; simp⟩

theorem Typing.rename {Γ Δ A t r1 r2} (m : Γ -⟨r1, r2⟩> Δ)
  : Γ ⊢ t : A -> Δ ⊢ t⟨r1, r2⟩ : A⟨r2⟩
| var (x := x) j1 => .var (m.act j1)
| app j1 j2 => app (j1.rename m) (j2.rename m)
| lam (A := A) j1 => lam (j1.rename $ m.lift [A])
| tapp j1 e => tapp (j1.rename m) (by simp [e])
| tlam j => tlam (j.rename $ m.lift_ty 1)

structure TypingSubst (σ : Subst Term) (τ : Subst Ty) (Γ Γ' : List Ty) where
  act : ∀ {x} {T : Ty}, Γ[x]? = some T -> Γ'[τ] ⊢ σ.act x : T[τ]

notation:35 Γ:35 " -[" σ "," τ "]> " Δ:35 => TypingSubst σ τ Γ Δ

theorem TypingSubst.lift {σ τ Γ Γ' A}
  (m : TypingSubst σ τ Γ Γ')
  : TypingSubst (σ.lift [Ty] A.length) τ (A ++ Γ) (A ++ Γ')
:= ⟨λ {x T} j => sorry⟩
  -- match x.decLt A.length with
  -- | isTrue h =>
  --   have lem1 := List.getElem?_append_left h ▸ j
  --   have lem2 : x < A[τ].length := by simp [h]
  --   have j' : (A[τ] ++ Γ'[τ]) ⊢ .var x : T[τ] := .var
  --     (by simp [List.getElem?_append_left lem2]; norm_subst [lem1])
  --     (.subst m.ty $ wf.get lem1)
  --   j' %simp [-Subst.lift, Subst.lift_act_lt h]
  -- | isFalse h =>
  --   have h : x ≥ A.length := by lia
  --   have lem1 := List.getElem?_append_right h ▸ j
  --   have lem2 := (m.act lem1).rename (.id Δ') (.add Γ'[τ] A[τ])
  --   lem2 %simp [-Subst.lift, Subst.lift_act_ge h]⟩

-- theorem TypingSubst.lift_ty {σ τ Δ Δ' Γ Γ'} (m : TypingSubst σ τ Δ Δ' Γ Γ')
--   : TypingSubst (σ >> RenVec.add [Term, Ty] [0, 1]) (τ.lift)
--     (() :: Δ) (() :: Δ')
--     Γ⟨.add Ty 1⟩ Γ'⟨.add Ty 1⟩
-- := ⟨.lift m.ty, λ {x T} j =>
--   have ⟨_, h⟩ := List.getElem?_eq_some_iff.1 j
--   have lem1 := congrArg (λ x => x⟨.sub Ty 1⟩) j
--   have lem2 := @m.act x T⟨.sub Ty 1⟩ $ lem1 %simp
--   lem2.rename (.succ Δ') (.id Γ'[τ]) %simp [<-h] ⟩

theorem Typing.subst {Γ Γ' A t} {σ : Subst Term} {τ : Subst Ty}
  (mσ : TypingSubst σ τ Γ Γ')
  : Γ ⊢ t : A -> Γ'[τ] ⊢ t[σ, τ] : A[τ]
| var (x := x) j => mσ.act j
| app j1 j2 => app (j1.subst mσ) (j2.subst mσ)
| lam (A := A) j => sorry --lam (j.subst (mσ.lift (.cons j1 .nil)) %simp)
| tapp j e => tapp (j.subst mσ) (by simp [e])
| tlam j => sorry --tlam (j.subst (mσ.lift_ty) %simp )

end SystemFWithData
