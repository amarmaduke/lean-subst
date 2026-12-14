import Examples.SystemFOmega.Typing
import Examples.SystemFOmega.Kinding.Normalization
open LeanSubst

namespace SystemFOmega

theorem Kinding.conv {Δ A K} : Δ ⊢ A : K -> Δ ⊢ A ≡ A : K
| var j => .var j
| lam j  => .lam_congr j.conv
| app j1 j2 => .app_congr j1.conv j2.conv
| all j => .all_congr j.conv
| arrow j1 j2 => .arrow_congr j1.conv j2.conv

theorem TypingConv.kinded {Δ A B K} : Δ ⊢ A ≡ B : K -> Δ ⊢ A : K ∧ Δ ⊢ B : K
| .sym j =>
  have ⟨h1, h2⟩ := j.kinded
  ⟨h2, h1⟩
| .var j => ⟨.var j, .var j⟩
| .lam_congr j1 =>
  have ⟨h1, h2⟩ := j1.kinded
  ⟨.lam h1, .lam h2⟩
| .app_congr j1 j2 => sorry
| .all_congr j => sorry
| .arrow_congr j1 j2 => sorry
| .beta j1 j2 =>
  have ⟨h1, h2⟩ := j1.kinded
  have ⟨h3, h4⟩ := j2.kinded
  ⟨.app (.lam h1) h3, sorry⟩

mutual
  theorem Kinding.SnNor.conv_trans {S Δ K A B C} (h1 : Δ ⊢ A ≡ B : K) (h2 : Δ ⊢ B ≡ C : K)
    : Kinding.SnNor S B -> Δ ⊢ A ≡ C : K
  | .lam _ j => sorry
  | .all j => sorry
  | .arrow j1 j2 => sorry
  | .neu j => sorry
  | .red j1 j2 =>
    have h1 := j1.conv_preservation h1
    have h2 := TypingConv.sym $ j1.conv_preservation (.sym h2)
    j2.conv_trans h1 h2

  theorem Kinding.SnNeu.conv_trans {S Δ K A B C} (h1 : Δ ⊢ A ≡ B : K) (h2 : Δ ⊢ B ≡ C : K)
    : Kinding.SnNeu S B -> Δ ⊢ A ≡ C : K
  | .var => sorry
  | .app j1 j2 => sorry

  theorem Kinding.SnRed.conv_preservation {S Δ K A B B'}
    : Δ ⊢ A ≡ B : K -> Kinding.SnRed S B B' -> Δ ⊢ A ≡ B' : K
  | .sym j, h => sorry
  | .var j, h => by cases h
  | .lam_congr j, h => sorry
  | .app_congr j1 j2, .beta j3 => sorry
  | .app_congr j1 j2, .app_step j3 => sorry
  | .all_congr j, h => sorry
  | .arrow_congr j1 j2, h => sorry
  | .beta j1 j2, h => sorry
end

theorem TypingConv.trans {Δ K A B C} : Δ ⊢ A ≡ B : K -> Δ ⊢ B ≡ C : K -> Δ ⊢ A ≡ C : K := sorry



end SystemFOmega
