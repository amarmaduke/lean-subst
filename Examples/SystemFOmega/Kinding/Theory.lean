import Examples.SystemFOmega.Typing
import Examples.SystemFOmega.Kinding.Par
open LeanSubst

namespace SystemFOmega

theorem Kinding.rename {Δ1 Δ2 K A r} (m : Δ1 -⟨r⟩> Δ2) : Δ1 ⊢ A : K -> Δ2 ⊢ A⟨r⟩: K := sorry

theorem TypingConv.rename {Δ1 Δ2 K A B r} (m : Δ1 -⟨r⟩> Δ2)
  : Δ1 ⊢ A ≡ B : K -> Δ2 ⊢ A⟨r⟩ ≡ B⟨r⟩ : K
:= sorry

theorem Kinding.subst {Δ1 Δ2 K A σ} (m : Δ1 -[σ]> Δ2) : Δ1 ⊢ A : K -> Δ2 ⊢ A[σ]: K := sorry

theorem TypingConv.subst {Δ1 Δ2 K A B σ} (m : Δ1 -[σ]> Δ2)
  : Δ1 ⊢ A ≡ B : K -> Δ2 ⊢ A[σ] ≡ B[σ] : K
:= sorry

theorem Kinding.beta {Δ K1 K2 A P} (j1 : Δ ⊢ A : K1) (j2 : K1::Δ ⊢ P : K2)
  : Δ ⊢ P[su A .: 𝐬0] : K2
:= subst (.cons (a := su A) (.id Δ) j1) j2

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
| .beta j1 j2 e => ⟨.app (.lam j1) j2, .beta j2 j1 %simp [e]⟩

theorem Typing.kinded {Δ Γ t A} : Δ & Γ ⊢ t : A -> Δ ⊢ A : ★
| var j1 j2 => j2
| lam j1 j2 => .arrow j1 (j2.kinded)
| app j1 j2 =>
  match j1.kinded with
  | .arrow q1 q2 => q2
| tlam j => .all j.kinded
| tapp j1 j2 e =>
  match j1.kinded with
  | .all q => .beta j2 q %simp [e]
| conv j1 j2 => j2.kinded.2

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

theorem TypingConv.arrow_inj {Δ A1 A2 B1 B2} (j : Δ ⊢ A1 -:> B1 ≡ A2 -:> B2 : ★)
  : Δ ⊢ A1 ≡ A2 : ★ ∧ Δ ⊢ B1 ≡ B2 : ★
:= sorry

theorem TypingConv.all_inj {Δ K1 K2 P1 P2} (j : Δ ⊢ ∀[K1] P1 ≡ ∀[K2] P2 : ★)
  : K1 = K2 ∧ K1::Δ ⊢ P1 ≡ P2 : ★
:= sorry

theorem TypingConv.arrow_all_inv {Δ K P A B} : ¬ (Δ ⊢ A -:> B ≡ ∀[K] P : ★) := sorry

end SystemFOmega
