import SK317End
import SK314End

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


open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal Read366
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))
variable {A : ℤ} {Z u : E}

/-- Original bounded-gap quantifiers of shortRows86 on the entire
symmetric block, for the marks in the application. -/
theorem symmetric318 (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(Z-Z^2*u))
    (hn : 0 < n) (he : Even n) (hx : Nonrational x y)
    (hT : Wdata x y T) (hst : SlotStable x y T)
    (hD : partition d D) {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∃ gap : ℕ,
      ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap), 0 < t ∧
        atBand d T D none σ η (Real.exp δ) t := by
  let ε := η / (4*n)
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hε : 0 < ε := by unfold ε; positivity
  have heps : (n:ℝ)*ε < η/2 := by
    unfold ε
    rw [show (n:ℝ)*(η/(4*n)) = η/4 by field_simp]
    linarith
  obtain ⟨a,ha',H⟩ := run225 d T D σ hn he hx hT hst hD hη hε heps
  refine ⟨a,ha',fun δ hδ => ?_⟩
  let ρ := Real.exp δ
  have hr : 1 < ρ := Real.one_lt_exp_iff.mpr hδ.1
  obtain ⟨K,hK⟩ := H δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (ceiling317 d D hA hz hu ha hx.1 hn he hD hr (show 0 < ε/8 by positivity))
  refine ⟨K,?_⟩
  filter_upwards [hK,eventually_ge_atTop N,eventually_gt_atTop 0] with j hj hN' hj'
  by_contra hf
  have hf' : ∀ t ∈ Set.Icc j (j+K+0), ¬ atBand d T D none σ η ρ t := by
    rw [add_zero]
    exact fun t ht h => hf ⟨t,ht,hj'.trans_le ht.1,h⟩
  obtain ⟨g,hg⟩ := hj 0 hf'
  have h := hg (j+K) ⟨le_rfl,by simp⟩
  apply h.not_ge
  refine (hN (j+K) (hN'.trans (Nat.le_add_right ..)) g).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_pos (zero_lt_one.trans hr) _).le
  linarith only [flagMass_nonneg hT]

theorem ownRows318 (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(Z-Z^2*u))
    (hx : Nonrational x y) (hn : 0 < n) (he : Even n) (hd : d.Regular)
    (b : Stage d) (hb : inputs d b) (h : remaining312 d hd b) :
    stageRuns312 d b := by
  intro i σ η hη
  cases i with
  | none =>
    obtain ⟨a,hat,hh⟩ := symmetric318 d b.family d.mesh σ hA hz hu ha hn he hx
      hb.1 hb.2.1 (partition184 d hd) hη
    exact ⟨a,hat,fun δ hδ => fromEventual276 (hh δ hδ)⟩
  | some i =>
    obtain ⟨a,hat,hh⟩ := scalar312 d hd b h i σ η hη
    refine ⟨a,hat,fun δ hδ => ?_⟩
    obtain ⟨gap,hg⟩ := hh δ hδ
    refine ⟨gap,fun B W => ?_⟩
    obtain ⟨t,ht,hw⟩ := hg B W
    refine ⟨t,ht,fun j hj => ?_⟩
    obtain ⟨k,hk,hk',he'⟩ := hw j hj
    exact ⟨k,hk,hk',(direct249 d b.family d.mesh i σ (partition184 d hd)
      (Real.one_lt_exp_iff.mpr hδ.1) k).mp he'⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.symmetric318
#print axioms Erdos366.Skeleton.Neutral.ownRows318
