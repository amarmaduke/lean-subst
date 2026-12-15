import Examples.SystemFOmega.Typing
import Examples.SystemFOmega.Kinding.Normalization
open LeanSubst

namespace SystemFOmega

theorem Kinding.conv {Δ A K} : Δ ⊢ A : K -> Δ ⊢ A ≡ A : K
| var j => .refl (.var j)
| lam j  => .lam_congr j.conv
| app j1 j2 => .app_congr j1.conv j2.conv
| all j => .all_congr j.conv
| arrow j1 j2 => .arrow_congr j1.conv j2.conv

theorem TypingConv.kinded {Δ A B K} : Δ ⊢ A ≡ B : K -> Δ ⊢ A : K ∧ Δ ⊢ B : K
| .refl j => ⟨j, j⟩
| .sym j => ⟨j.kinded.2, j.kinded.1⟩
| .trans j1 j2 => ⟨j1.kinded.1, j2.kinded.2⟩
| .lam_congr j1 =>
  have ⟨h1, h2⟩ := j1.kinded
  ⟨.lam h1, .lam h2⟩
| .app_congr j1 j2 => sorry
| .all_congr j => sorry
| .arrow_congr j1 j2 => sorry
| .beta j1 j2 e =>
  sorry


end SystemFOmega
