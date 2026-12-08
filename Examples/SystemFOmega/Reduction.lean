import Examples.SystemFOmega.Term
open LeanSubst

namespace SystemFOmega

inductive Ty.Red : Ty -> Ty -> Prop where
| beta {K b t} : Ty.Red ((λ[K] b) `• t) b[su t .: 𝐬0]
| lam_congr {K1 K2 t t'} : Ty.Red t t' -> Ty.Red (λ[K1] t) (λ[K2] t')
| app_congr1 {f f' a} : Ty.Red f f' -> Ty.Red (f `• a) (f' `• a)
| app_congr2 {f a a'} : Ty.Red a a' -> Ty.Red (f `• a) (f `• a')
| all_congr {K1 K2 P P'} : Ty.Red P P' -> Ty.Red (∀[K1] P) (∀[K2] P')
| arrow_congr1 {A A' B} : Ty.Red A A' -> Ty.Red (A -:> B) (A' -:> B)
| arrow_congr2 {A B B'} : Ty.Red B B' -> Ty.Red (A -:> B) (A -:> B')

infix:160 " ~t> " => Ty.Red
infix:160 " ~t>* " => Star Ty.Red
infix:160 " =t= " => Conv Ty.Red

end SystemFOmega
