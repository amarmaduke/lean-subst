import Examples.SystemFOmega.Typing
open LeanSubst

namespace SystemFOmega

inductive Par : Ty -> Ty -> Prop where
| beta {A b b' t t'} : Par b b' -> Par t t' -> Par ((λ[A] b) `• t) b'[su t' .: 𝐬0]
| var {x} : Par t#x t#x
| lam {A t t'} : Par t t' -> Par (λ[A] t) (λ[A] t')
| app {f f' a a'} : Par f f' -> Par a a' -> Par (f `• a) (f' `• a')
| all {K P P'} : Par P P' -> Par (∀[K] P) (∀[K] P')
| arr {A A' B B'} : Par A A' -> Par B B' -> Par (A -:> B) (A' -:> B')

theorem Par.refl A : Par A A := sorry

instance : HasTriangle Par where
  complete := sorry
  triangle := sorry

end SystemFOmega
