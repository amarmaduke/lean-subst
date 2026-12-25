import Examples.CC.Term
import Examples.CC.Typing
open LeanSubst

namespace CC

theorem TypingConv.typed : Γ ⊢ t1 ≡ t2 : A -> Γ ⊢ t1 : A ∧ Γ ⊢ t2 : A := sorry

mutual
theorem Typing.classification {Γ A t} : Γ ⊢ t : A -> A = □ ∨ (∃ (u : Univ), Γ ⊢ A : u)
| .ax => sorry
| .var j1 j2 => sorry
| .lam j1 j2 => sorry
| .app j1 j2 e => sorry
| .pi j1 j2 => sorry
| .conv j1 j2 =>
  have ⟨j2l, j2r⟩ := j2.typed
  match j1.classification with
  | .inl e => sorry
  | .inr ⟨u, j3⟩ =>
    sorry

theorem TypingConv.classification : Γ ⊢ t1 ≡ t2 : A -> True := sorry
end

inductive Level where
| term | type | kind | unknown

def Level.up : Level -> Level
| term => type
| type => kind
| _ => unknown

@[simp]
def Univ.classify : Univ -> Level
| .t => .type
| .k => .kind

@[simp]
def Term.classify : Term -> Level
| #[u] t => u.classify
| univ u => u.classify.up
| λ[A] t => t.classify
| f `• a => f.classify
| Π[A] B => B.classify

theorem Typing.test {Γ A t} : Γ ⊢ t : A -> t.classify ≠ .unknown := sorry

theorem classify_term {Γ A t} : Γ ⊢ t : A -> t.classify = .term -> Γ ⊢ A : ★
| .ax, h => sorry
| .var j1 j2, h => sorry
| .lam j1 j2, h => sorry
| .app j1 j2 e, h => sorry
| .pi j1 j2, h => sorry
| .conv j1 j2, h =>
  have j1' := classify_term j1 h
  sorry

theorem classify_type {Γ A t} : Γ ⊢ t : A -> t.classify = .type -> Γ ⊢ A : □ := sorry

theorem classify_kind {Γ A t} : Γ ⊢ t : A -> t.classify = .kind -> A = □ := sorry

theorem classify_conv : Γ ⊢ t1 ≡ t2 : A -> t1.classify = t2.classify := sorry

-- mutual

--   -- theorem Typing.classify_term (h : t.classify =)

-- end

end CC
