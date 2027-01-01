import M68Source
import W68Frobenius
import V68Joint
import H68Source
import T68Source
import H68Profiles

namespace Erdos366.Gate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
open Erdos366.Frob Erdos366.Tile Erdos366.Raise

open Erdos366.First Erdos366.Product Erdos366.Scale
open scoped NumberField

/-- Spectral 6780–6883 for a single supplied scaled model. The same model
is used throughout. Each comparison quantifies over its original requests.
The fixed realization in convexity and the fresh origin for costs are explicit. -/
structure ArithmeticJets (Z : ScaledModel v κ) : Prop where
  reduction : ∀ {f : ℝ → ℝ} {E : Type} [Field E] [NumberField E] {n l L m M j J : ℕ} {b : Set ℝ}
    [IsGalois ℚ E] (I : Sector)
    (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (a : ℝ) (_hκ : 0 < κ) (_hJ : 1 ≤ J) (_hn : 1 ≤ n) (_hj : j ≤ J)
    (_hl : J+n-1 ≤ l) (_hL : l ≤ L) (_hm : l < m) (_hM : L < M)
    (_hb : IsBand b) (_hf : Window 0 f) (_hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (_he : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ min (n:ℝ) ((p:ℝ)^(m-l))*Real.log p)
    (_he' : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ min (n:ℝ) ((p:ℝ)^(M-L))*Real.log p),
    (arithmetic Z I ι σ a j l m f).pull (up a) (red Z E _hL) =
      arithmetic Z I ι σ a j L M f

  root : ∀ {f : ℝ → ℝ} {E : Type} [Field E] [NumberField E] {n l m M j J : ℕ} {b : Set ℝ}
    [IsGalois ℚ E] (I : Sector)
    (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (a : ℝ) (_hκ : 0 < κ) (_hJ : 1 ≤ J) (_hn : 1 ≤ n) (_hj : j ≤ J)
    (_hl : J+n-1 ≤ l) (_hm : l < m) (_hM : l < M)
    (_hb : IsBand b) (_hf : Window 0 f) (_hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (_he : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ min (n:ℝ) ((p:ℝ)^(m-l))*Real.log p)
    (_he' : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ min (n:ℝ) ((p:ℝ)^(M-l))*Real.log p),
    arithmetic Z I ι σ a j l m f = arithmetic Z I ι σ a j l M f

  profiles : ∀ {f : ℝ → ℝ} {E : Type} [Field E] [NumberField E] {n L m j J : ℕ} {b : Set ℝ}
    (I : Sector) [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (a : ℝ) (w : PPlace E v.resPrime)
    (_hκ : 0 < κ) (_hJ : 1 ≤ J) (_hn : 1 ≤ n) (_hj : j ≤ J)
    (_hl : J+n-1 ≤ L) (_hm : L < m) (_hb : IsBand b)
    (_hf : Admissible b (top v.resPrime n L m) f),
    let P := arithmetic Z I ι σ a j L m f
    let C := BProbe.scale Z.U I (j * ∫ z in b, f z ∂logHaar)
    (j = 0 → P = Probe.tap (up a)) ∧
    (∀ k, j ≤ k → k ≤ J → P ≤ arithmetic Z I ι σ a k L m f) ∧
    P ≤ Probe.tap (up (essSup (fun z => a + f z) logHaar)) ∧
    (∀ S, S ≤ I → P.res S = arithmetic Z S ι σ a j L m f) ∧
    (∀ s, arithmetic Z I ι σ (a+s) j L m f = P.shift (up s)) ∧
    (∀ t, a ≤ t → P ⊔ Probe.tap (up t) = arithmetic Z I ι σ t j L m (lowered (t-a) f)) ∧
    P.cap (up a) ≤ C ∧ (SimpleBand ((p:ℝ)^w.val.f) b → P.cap (up a) = C)

  maximum : ∀ {E : Type} [Field E] [NumberField E] {n L m j J : ℕ} {b : Set ℝ}
    (I : Sector) [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (a : ℝ) (_hκ : 0 < κ) (_hJ : 1 ≤ J) (_hn : 1 ≤ n)
    (_hj : j ≤ J) (_hl : J+n-1 ≤ L) (_hm : L < m) (_hb : IsBand b)
    {δ : Type*} (D : Finset δ) (F : δ → ℝ → ℝ)
    (_hF : ∀ i ∈ D, Admissible b (top v.resPrime n L m) (F i)),
    arithmetic Z I ι σ a j L m (high D F) =
      stack (up a) D fun i => arithmetic Z I ι σ a j L m (F i)

  convex : ∀ {D : Z.ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {A : ∀ i, Env (D i)} {θ : ℝ} {δ : Type*} {U : Finset δ}
    {R₀ R₁ Rm : δ → Read Z.series A}
    (B : Read Z.series A) (_hθ : θ ∈ Icc 0 1)
    (_hyp : ∀ k ∈ U, Segment Z θ (R₀ k) (R₁ k) (Rm k)),
    Read.Interp θ (B ⊔ U.sup R₀) (B ⊔ U.sup R₁) (B ⊔ U.sup Rm) ∧
    (B ⊔ U.sup Rm).cost ≤
      (1-θ) • (B ⊔ U.sup R₀).cost + θ • (B ⊔ U.sup R₁).cost ∧
    (B ⊔ U.sup Rm).cost - B.cost ≤
      (1-θ) • ((B ⊔ U.sup R₀).cost - B.cost) +
        θ • ((B ⊔ U.sup R₁).cost - B.cost)

  scalars : ∀ {f : ℝ → ℝ} {E : Type} [Field E] [NumberField E] {n L m j J : ℕ} {b : Set ℝ}
    (I : Sector) [IsGalois ℚ E]
    (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E) (a : ℝ)
    (_hκ : 0 < κ) (_hJ : 1 ≤ J) (_hn : 1 ≤ n) (_hj : j ≤ J)
    (_hL : J+n-1 ≤ L) (_hm : L < m) (_hb : IsBand b)
    (_hf : Admissible b (top v.resPrime n L m) f),
    let G := branchOf (v := v) ι σ
    ∃ t : IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G),
    ∃ ht : Valued.v (algebraMap
      (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G))
      (IsDedekindDomain.HeightOneSpectrum.adicCompletion E (Tile.place G)) t) = WithZero.exp (-1 : ℤ),
    letI := finite_local G t ht ((Tile.place G).e * L)
    let jet := arithmetic Z I ι σ a j L m
    (∀ y : ModO E (p^L), (jet f).pull (up a) (fun _ => AddMonoidHom.mulLeft y) ≤ jet f) ∧
    (Ideal.span ({t^((Tile.place G).e*L)} : Set (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G))) = Ideal.span ({(p : IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G))^L} : Set (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G)))) ∧
    ∃ D : (ℝ → ℝ) → Probe Z.series I (fun _ => (LocalAlphabet G t ((Tile.place G).e * L))),
      (∀ g, Admissible b (top v.resPrime n L m) g →
        (D g).pull (up a) (fun _ => (localProject G (le_refl ((Tile.place G).e * L)) t ht).toAddMonoidHom) = jet g) ∧
      (∀ y : LocalAlphabet G t ((Tile.place G).e * L), IsUnit y → (D f).pull (up a) (fun _ => AddMonoidHom.mulLeft y) = D f) ∧
      (1 ≤ j → ∀ x : IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G), x ≠ 0 →
        D (trim (localHeight G x + (j-1:ℝ) * digit G) f) ≤
          (D f).pull (up a) (fun _ => AddMonoidHom.mulLeft (Ideal.Quotient.mk _ x)) ∧
        (D f).pull (up a) (fun _ => AddMonoidHom.mulLeft (Ideal.Quotient.mk _ x)) ≤
          D (trim (max 0 (localHeight G x - (j-1:ℝ) * digit G)) f))

  first : ∀ {f : ℝ → ℝ} {E : Type} [Field E] [NumberField E] {n L m : ℕ} {b : Set ℝ}
    [IsGalois ℚ E] (I : Sector) (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E) (a : ℝ)
    (φ : ∀ i, ModO E (v.resPrime.val^L) →+ Out Z L i)
    (_hφ : Label Z (branchOf (v := v) ι σ) L φ)
    (_hκ : 0 < κ) (_hn : 1 ≤ n) (_hl : n ≤ L) (_hm : L < m)
    (_hb : IsBand b) (_hf : Admissible b (top v.resPrime n L m) f)
    (Ω : World Z.series) (x : Ω.Val (fun _ => ModO E (p^L)))
    (_ht : Ω.Has (Probe.tap (up a) : Probe Z.series I _) x) (y : Ω.Val Z.R)
    (_hy : Ω.Has (Probe.tap (up a) : Probe Z.series I _) y)
    (_he : ∀ᶠ i in Z.U, ∀ ω, Red.mk (p^L) (y i ω) = φ i (x i ω)),
    Ω.Has (arithmetic Z I ι σ a 1 L m f) x ↔
      Ω.Has (Z.win I .id a (fun r => a + f (r/κ))) y

  label : ∀ {E : Type} [Field E] [NumberField E] (G : Fontaine.Branch v.resPrime E)
    (L : ℕ), ∃ q, Label Z G L q

  lift : ∀ {E : Type} [Field E] [NumberField E] {L : ℕ} (I : Sector) (φ : ∀ i, ModO E (v.resPrime.val^L) →+ Out Z L i)
    (a : ℝ) (Ω : World Z.series) (x : Ω.Val (fun _ => ModO E (v.resPrime.val^L)))
    (_ht : Ω.Has (Probe.tap (up a) : Probe Z.series I _) x),
    ∃ y : Ω.Val Z.R, Ω.Has (Probe.tap (up a) : Probe Z.series I _) y ∧
      ∀ i ω, Red.mk (v.resPrime.val^L) (y i ω) = φ i (x i ω)

  products : ∀ {f : ℝ → ℝ} {E : Type} [Field E] [NumberField E] {n L m J : ℕ} {b : Set ℝ}
    {g : ℝ → ℝ} {I₁ I₂ : Sector} {C : Cut} {s t : Set ℝ} {h : ℝ → ℝ} {j₁ j₂ : ℕ}
    [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E) (a : ℝ)
    (_hκ : 0 < κ) (_hJ : 1 ≤ J) (_hn : 1 ≤ n)
    (_hj : j₁+j₂ ≤ J) (_hL : J+n-1 ≤ L) (_hm : L < m)
    (_h₁ : I₁ ≤ C.I) (_h₂ : I₂ ≤ C.I) (_hd : Between I₁ I₂ C.J)
    (_hs : IsBand s) (_ht : IsBand t) (_hb : IsBand b)
    (_hf : Admissible s (top v.resPrime n L m) f)
    (_hg : Admissible t (top v.resPrime n L m) g)
    (_hh : Admissible b (top v.resPrime n L m) h)
    (_he : Prices I₁ I₂ C.J b j₁ j₂ f g h)
    (Ω : World Z.series) (x y : Ω.Val (fun _ => ModO E (p^L)))
    (_hx : Ω.Has (arithmetic Z I₁ ι σ a j₁ L m f) x)
    (_hy : Ω.Has (arithmetic Z I₂ ι σ a j₂ L m g) y),
    Output Z ι σ a C (j₁+j₂) L m h Ω (x*y)

  rectangles : ∀ {E : Type} [Field E] [NumberField E] {n L m J : ℕ} {b : Set ℝ}
    {I₁ I₂ : Sector} {C : Cut} {s t : Set ℝ} {j₁ j₂ : ℕ}
    [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E) (a : ℝ)
    (u u₂ w : ℝ) (_hκ : 0 < κ) (_hJ : 1 ≤ J) (_hn : 1 ≤ n)
    (_hj : j₁+j₂ ≤ J) (_hL : J+n-1 ≤ L) (_hm : L < m)
    (_h₁ : I₁ ≤ C.I) (_h₂ : I₂ ≤ C.I) (_hd : Between I₁ I₂ C.J)
    (_hs : IsBand s) (_ht : IsBand t) (_hb : IsBand b)
    (_hf : Admissible s (top v.resPrime n L m) (rise 0 (u-a) s))
    (_hg : Admissible t (top v.resPrime n L m) (rise 0 (u₂-a) t))
    (_hh : Admissible b (top v.resPrime n L m) (rise 0 (w-a) b))
    (_he : ∀ r₁ r₂, Shares I₁ I₂ C.J r₁ r₂ → ∀ z ∈ b,
      (0 < j₁ → r₁*z ∈ s ∧ w-a ≤ r₁*(u-a)) ∧
      (0 < j₂ → r₂*z ∈ t ∧ w-a ≤ r₂*(u₂-a)))
    (Ω : World Z.series) (x y : Ω.Val (fun _ => ModO E (p^L)))
    (_hx : Ω.Has (arithmetic Z I₁ ι σ a j₁ L m (rise 0 (u-a) s)) x)
    (_hy : Ω.Has (arithmetic Z I₂ ι σ a j₂ L m (rise 0 (u₂-a) t)) y),
    Output Z ι σ a C (j₁+j₂) L m (rise 0 (w-a) b) Ω (x*y)

  frobenius : ∀ {f : ℝ → ℝ} {E : Type} [Field E] [NumberField E] {n L m j k J : ℕ} {b : Set ℝ}
    [IsGalois ℚ E] (I : Sector) (ι : E →+* ℂ_[v.resPrime]) (σ g₀ : Gal(E/ℚ)) {i : ℕ}
    (w : PPlace E v.resPrime) (_hι : PPlace.ofHom v.resPrime ι = w)
    (_hσ : IsArithFrobAt ℤ σ w.val.asIdeal) (a : ℝ)
    (_hκ : 0 < κ) (_hi : 1 ≤ i) (_hk : 1 ≤ k) (_hkj : k ≤ j)
    (_hj : j ≤ J) (_hn : 1 ≤ n) (_hl : J+n-1 ≤ L) (_hm : L < m)
    (_hb : IsBand b) (_hf : Window 0 f)
    (_hs : ∀ᵐ z ∂logHaar, z ∉ liftedBand ((p:ℝ)^i) b → f z = 0)
    (_he : ∀ᵐ z ∂logHaar, z ∈ liftedBand ((p:ℝ)^i) b →
      z * f z ≤ min (n:ℝ) ((p:ℝ)^(m-L)) * Real.log p)
    (_hd : ∀ᵐ z ∂logHaar, z ∈ liftedBand ((p:ℝ)^i) b →
      z * f z ≤ ((j-k+1:ℕ):ℝ) * (Real.log p / w.val.e)),
    let V := arithmetic Z I ι (σ^i * g₀) a k L m f
    let U := arithmetic Z I ι g₀ a j L m (fun z => f ((p:ℝ)^i*z))
    IsBand (liftedBand ((p:ℝ)^i) b) ∧
    Admissible b (top v.resPrime n L m) (fun z => f ((p:ℝ)^i*z)) ∧
    V ≤ U ∧ (k = j → V = U)

  ordinary : ∀ {f : ℝ → ℝ} {E : Type} [Field E] [NumberField E] {n L m j : ℕ} {b : Set ℝ}
    [IsGalois ℚ E] (I : Sector) (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E) (a : ℝ)
    (φ : ∀ i, ModO E (v.resPrime.val^L) →+ Out Z L i)
    (g₀ : E ≃ₐ[ℚ] E) (w : PPlace E v.resPrime)
    (_hι : PPlace.ofHom v.resPrime ι = w)
    (_hσ : IsArithFrobAt ℤ σ w.val.asIdeal) (_h₁ : w.val.e = 1)
    (_hφ : Label Z (branchOf (v := v) ι (σ * g₀)) L φ)
    (_hκ : 0 < κ) (_hj : 1 ≤ j) (_hn : 1 ≤ n) (_hl : j+n-1 ≤ L) (_hm : L < m)
    (_hb : IsBand b) (_hf : Admissible b (top v.resPrime n L m) f)
    (_hd : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ (j:ℝ)*Real.log p)
    (Ω : World Z.series) (x : Ω.Val (fun _ => ModO E (p^L)))
    (_ht : Ω.Has (Probe.tap (up a) : Probe Z.series I _) x) (y : Ω.Val Z.R)
    (_hy : Ω.Has (Probe.tap (up a) : Probe Z.series I _) y)
    (_he : ∀ᶠ i in Z.U, ∀ ω, Red.mk (p^L) (y i ω) = φ i (x i ω))
    (_hx : Ω.Has (arithmetic Z I ι g₀ a j L m (fun z => f ((p:ℝ)*z))) x),
    Ω.Has (Z.win I .id a (fun r => a + f (r/κ))) y

  low : ∀ {f : ℝ → ℝ} {E : Type} [Field E] [NumberField E] {n L m j J : ℕ} {b : Set ℝ}
    (I : Sector) [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    {a t : ℝ} (_ht : a ≤ t)
    (_hκ : 0 < κ) (_hJ : 1 ≤ J) (_hn : 1 ≤ n) (_hl : J+n-1 ≤ L) (_hm : L < m)
    (_hj : j ≤ J) (_hb : IsBand b) (_hi : SimpleBand ((p:ℝ)^(Tile.place (branchOf (v := v) ι σ)).f) b)
    (_hu : ∀ᵐ z ∂logHaar, ∃ i : ℤ, ((p:ℝ)^(Tile.place (branchOf (v := v) ι σ)).f)^i*z ∈ b)
    (_hf : Window 0 f) (_hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (_hc : ∀ᵐ z ∂logHaar, z ∈ b → f z = t-a)
    (_hd : ∀ᵐ z ∂logHaar, z ∈ b → z*f z ≤ Real.log p / (Tile.place (branchOf (v := v) ι σ)).e)
    (π : (Tile.place (branchOf (v := v) ι σ)).adicCompletionIntegers E)
    (_hπ : Valued.v (algebraMap ((Tile.place (branchOf (v := v) ι σ)).adicCompletionIntegers E)
      ((Tile.place (branchOf (v := v) ι σ)).adicCompletion E) π) = WithZero.exp (-1 : ℤ)),
    letI := finite_local (branchOf (v := v) ι σ) π _hπ j
    arithmetic Z I ι σ a j L m f =
      (Probe.tap (up t)).pull (up a)
        (fun _ => (localProject (branchOf (v := v) ι σ) (in_range (branchOf (v := v) ι σ) (show j ≤ L by omega)) π _hπ).toAddMonoidHom)

  cost : ∀ {I : Sector} {D : Type} [Finite D] [Nonempty D]
    {δ : Type} [Fintype δ] {Y : δ → Type} [∀ r, Finite (Y r)] [∀ r, Nonempty (Y r)]
    {q : ∀ r, D → Y r} {Q : δ → ℝ → Read Z.series (fun _ => Env.atom I D)} {s : δ → ℝ}
    {a c : ℝ} (_hc : c ≤ a)
    (_h : ∀ r, Original Z I D (Y r) (q r) (Q r) (s r))
    (_hu : Uniform (fun x r => q r x)),
    (Read.tap (up (a-c)) (fun _ => id) ⊔ (Finset.univ.sup fun r => Q r (a-c))).cost -
      (Read.tap (up (a-c)) (fun _ => id) : Read Z.series (fun _ => Env.atom I D)).cost =
      Asymptotic.const Z.U (I.mass * ∑ r, s r)

  independent : ∀ {I : Sector} {δ : Type} [Fintype δ] {Y : δ → Type} [∀ r, Finite (Y r)] [∀ r, Nonempty (Y r)]
    {s : δ → ℝ}
    {a c : ℝ} (_hc : c ≤ a)
    {P : δ → ℝ → Read Z.series (fun _ => Env.atom I ((r : δ) → Y r))}
    (_h : ∀ r, Original Z I ((r : δ) → Y r) (Y r) (fun x => x r) (P r) (s r)),
    (Read.tap (up (a-c)) (fun _ => id) ⊔ (Finset.univ.sup fun r => P r (a-c))).cost -
      (Read.tap (up (a-c)) (fun _ => id) :
        Read Z.series (fun _ => Env.atom I ((r : δ) → Y r))).cost =
      Asymptotic.const Z.U (I.mass * ∑ r, s r)

/-- All six parts, including the opening comparison of admissible frames. -/
theorem theorem_6_8 (Z : ScaledModel v κ) : ArithmeticJets Z where
  reduction := @Erdos366.Rho.compatibility K _ _ v κ Z
  root := @Erdos366.Rho.root_independence K _ _ v κ Z
  profiles := @Erdos366.Raise.profiles K _ _ v κ Z
  maximum := @Erdos366.Raise.merge_all K _ _ v κ Z
  convex := @Erdos366.Raise.joint_rectangles K _ _ v κ Z
  scalars := @Erdos366.Scale.scalars K _ _ v κ Z
  first := @Erdos366.First.first_layer K _ _ v κ Z
  label := @Erdos366.First.exists_label K _ _ v κ Z
  lift := @Erdos366.First.exists_lift K _ _ v κ Z
  products := @Erdos366.Gate.products K _ _ v κ Z
  rectangles := @Erdos366.Gate.constant_products K _ _ v κ Z
  frobenius := @Erdos366.Frob.theorem_6_8_v K _ _ v κ Z
  ordinary := @Erdos366.First.unramified K _ _ v κ Z
  low := @Erdos366.Tile.low_energy K _ _ v κ Z
  cost := @Erdos366.Product.tile_cost K _ _ v κ Z
  independent := @Erdos366.Product.independent_tiles K _ _ v κ Z

end
end Erdos366.Gate
