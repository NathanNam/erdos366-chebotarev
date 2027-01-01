import X68Law

namespace Erdos366.Scale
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
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

variable (Z) (I : Sector) [IsGalois ℚ E]

/-- Theorem 6.8(ii), lines 6810–6820. All clipped readings use one family
on the completed local quotient, identified with the p^L quotient. -/
theorem scalars (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E) (a : ℝ)
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hj : j ≤ J)
    (hL : J+n-1 ≤ L) (hm : L < m) (hb : IsBand b)
    (hf : Admissible b (top v.resPrime n L m) f) :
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
          D (trim (max 0 (localHeight G x - (j-1:ℝ) * digit G)) f)) := by
  let G := branchOf (v := v) ι σ
  obtain ⟨t,ht⟩ := uniformizer_exists (Tile.place G)
  exact ⟨t,ht,all_shifts Z I G t ht a hκ hm (by omega) hn
    (j := j) (by omega) hb hf⟩

end
end Erdos366.Scale
