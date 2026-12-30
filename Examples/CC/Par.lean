import Examples.CC.Term
open LeanSubst

namespace CC

inductive Par : Term -> Term -> Prop where
| var {x} : Par #x #x
| univ {u : Univ} : Par u u
| lam {A A' t t'} : Par A A' -> Par t t' -> Par (λ[A] t) (λ[A'] t')
| app {f f' a a'} : Par f f' -> Par a a' -> Par (f `• a) (f' `• a')
| pi {A A' B B'} : Par A A' -> Par B B' -> Par (Π[A] B) (Π[A'] B')
| beta {A b b' t t'} : Par b b' -> Par t t' -> Par ((λ[A] b) `• t) b'[su t' .: 𝐬0]

infix:59 " -p> " => Par
infix:59 " -pa> " => ActionRed Par
infix:59 " -p>* " => Star Par
infix:59 " =p= " => Conv Par

theorem Par.refl : ∀ t, t -p> t
| #_=> var
| .univ _ => univ
| λ[A] t => lam (refl A) (refl t)
| f `• a => app (refl f) (refl a)
| Π[A] B => pi (refl A) (refl B)

theorem Par.rename {t s} {r : Ren Term} : t -p> s -> t⟨r⟩ -p> s⟨r⟩
| var => var
| univ => sorry
| lam j1 j2 => sorry
| app j1 j2 => sorry
| pi j1 j2 => sorry
| beta j1 j2 => sorry

theorem Par.subst {t s} {σ τ : Subst Term} (h : ∀ i, σ.act i -p> τ.act i)
  : t -p> s -> t[σ] -p> s[τ]
| var (x := x) => h x
| univ => sorry
| lam j1 j2 => sorry
| app j1 j2 => sorry
| pi j1 j2 => sorry
| beta j1 j2 => sorry

@[simp]
def Term.compl : Term -> Term
| #x => #x
| univ u => univ u
| Π[A] B => Π[A.compl] B.compl
| λ[A] t => λ[A.compl] t.compl
| (λ[_] b) `• t => b.compl[su t.compl .: 𝐬0]
| f `• a => f.compl `• a.compl

theorem Par.triangle {t s} : t -p> s -> s -p> t.compl := sorry

instance : HasTriangle Par where
  complete := Term.compl
  triangle := Par.triangle

end CC
