import SK307End
import SK308End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
open scoped BigOperators
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

/-- The single outside table controls *all* possible excesses on a
successful band, even when the original matching tables differ. -/
theorem controls309 (hn : 0 < n) (he : Even n) (hy : y ≠ 0)
    (hc : ∃ u v : Gal(E/ℚ), u (v (x/y)) ≠ v (u (x/y)))
    (hT : Wdata x y T) (hD : partition d D) {ρ ε : ℝ} (hr : 1 < ρ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, element249 D (outside307 (x/y) D) (ε/16) ρ j →
      ∀ g : Gal(E/ℚ), matching223 x y (g x) (g y) D (ρ^j) ρ ≤
        ρ^j*(2/3 + flagMass T/2 + ε/8) := by
  have ht := mass307 d D hn he hD hc
  filter_upwards [upper223 d D hn he hD hr (show 0 < ε/16 by positivity),
    pressure305 d T D hn he hT hD hr hε] with j hj hp
  rintro ⟨a,ha,hf,harch⟩ g
  by_contra! h
  obtain ⟨φ,hφ⟩ := hp g h
  have hm : common307 (x/y) g := fun _ h' =>
    center306 hy (φ:=φ) (by linarith only [hφ,flagMass_nonneg hT]) h'
  have hs := pow_pos (zero_lt_one.trans hr) j
  have hf' (v : FinPlace E) : v.abv a ≤ (v.resPrime.val : ℝ) ^
      quota249 D (off249 x y D g) (ρ^j) ρ v := by
    have hpos : (1:ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
    exact (hf v).trans (pow_le_pow_right₀ hpos (below307 D hy hm _ _ v))
  have hh := global248 _ (offMean249 (x:=x) (y:=y) D g hs hr) a ha hf' harch
  have hw := mul_nonneg hs.le (flagMass_nonneg hT)
  linarith only [h,hh,hj,hw,mul_le_mul_of_nonneg_left ht hs.le]

/-- A single scalar run suffices for the entire symmetric block.
The gap for the conclusion increases only by the fixed prefix K. -/
theorem one309 (hn : 0 < n) (he : Even n) (hx : Nonrational x y)
    (hc : ∃ u v : Gal(E/ℚ), u (v (x/y)) ≠ v (u (x/y)))
    (hT : Wdata x y T) (hst : Global366.GainLink.SlotStable x y T)
    (hD : partition d D) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (heps : (n:ℝ)*ε < η/2) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (element249 D (outside307 (x/y) D) (ε/16) (Real.exp δ)) →
        runs276 (fun j => 0 < j ∧ atBand d T D none σ η (Real.exp δ) j) := by
  obtain ⟨a,ha,A⟩ := run225 d T D σ hn he hx hT hst hD hη hε heps
  refine ⟨a,ha,fun δ hδ hm => ?_⟩
  obtain ⟨L,hw⟩ := hm
  obtain ⟨K,hK⟩ := A δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (controls309 d T D hn he hx.1 hc hT hD (Real.one_lt_exp_iff.mpr hδ.1) hε)
  apply align278 hK (L := L)
  intro B W
  obtain ⟨t,ht,h⟩ := hw (max B N) W
  refine ⟨t,(max_le_iff.mp ht).1,fun j hj g => ?_⟩
  obtain ⟨k,hk,he'⟩ := h j hj
  exact ⟨k,hk,(hN k ((max_le_iff.mp ht).2.trans (hj.1.trans hk.1)) he' g).not_gt⟩

open Global366.Mark24 Read366

/-- For every actual large mark, the test table is the same for
every requested symmetric label. -/
theorem marked309 {A : ℤ} {Z u : E} (hA : A ≤ -(2^60))
    (hz : Z^2+Z+1=0) (hu : FullPoly (A:E) u=0)
    (ha : x/y = (1-u)/(Z-Z^2*u))
    (hn : 0 < n) (he : Even n) (hx : Nonrational x y)
    (hT : Wdata x y T) (hst : Global366.GainLink.SlotStable x y T)
    (hD : partition d D)
    (h : ∀ θ : ℝ, 0 < θ → ∃ b : ℝ, 0 < b ∧ ∀ δ ∈ Set.Ioo 0 b,
      runs276 (element249 D (outside307 (x/y) D) θ (Real.exp δ))) :
    ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (fun j => 0 < j ∧ atBand d T D none σ η (Real.exp δ) j) := by
  have hc : ∃ f g : Gal(E/ℚ), f (g (x/y)) ≠ g (f (x/y)) := by
    rw [ha]
    exact noncommute308 hA hz hu
  intro η hη
  let ε := η / (4*n)
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hε : 0 < ε := by unfold ε; positivity
  have heps : (n:ℝ)*ε < η/2 := by
    unfold ε
    rw [show (n:ℝ)*(η/(4*n)) = η/4 by field_simp]
    linarith
  obtain ⟨a,hat,ha'⟩ := one309 d T D σ hn he hx hc hT hst hD hη hε heps
  obtain ⟨b,hb,hb'⟩ := h (ε/16) (by positivity)
  exact ⟨min a b,lt_min hat hb,fun δ hδ =>
    ha' δ ⟨hδ.1,hδ.2.trans_le (min_le_left ..)⟩ (hb' δ ⟨hδ.1,hδ.2.trans_le (min_le_right ..)⟩)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.controls309
#print axioms Erdos366.Skeleton.Neutral.one309
#print axioms Erdos366.Skeleton.Neutral.marked309
