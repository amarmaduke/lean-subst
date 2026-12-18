import Examples.SystemFOmega.Typing
import Examples.SystemFOmega.Kinding.Normalization
import Examples.SystemFOmega.Kinding.Par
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

theorem TypingConv.par {Δ K A B} : Δ ⊢ A ≡ B : K -> Conv Par A B
| .refl j => .refl
| .sym j => j.par.sym
| .trans j1 j2 => j1.par.trans j2.par
| .lam_congr j1 => sorry
| .app_congr j1 j2 => sorry
| .all_congr j => sorry
| .arrow_congr j1 j2 => sorry
| @TypingConv.beta Δ A' B' b a t j1 j2 e =>
  have lem := @Conv.forward_right _ Par ((λ[A']b) `• a) _ _ .refl (.beta (.refl _) (.refl _))
  lem %simp [e]

-- theorem TypingConv.from_par_step {Δ K A B} (j : Δ ⊢ A : K)
--   : Par A B -> Δ ⊢ A ≡ B : K

-- theorem TypingConv.from_par {Δ K A B} (j1 : Δ ⊢ A : K) (j2 : Δ ⊢ B : K)
--   : Conv Par A B -> Δ ⊢ A ≡ B : K
-- | .refl => .refl j1
-- | .forward h r => sorry
-- | .backward h r => sorry


end SystemFOmega
