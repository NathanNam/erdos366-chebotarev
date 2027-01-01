import SK312Scalar
import SK311End
import SK309End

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
open Global366.RealLocal

/-- Request the still missing scalar labels, only at this field and
point. The family of stages may vary with the presentation. -/
def scalarPoint312 (x y : E) : Prop :=
  ∀ n : ℕ, 0 < n → Even n → ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
    (p : Presentation x y P S L n) (hp : p.Regular) (b : Stage p), inputs p b →
      remaining312 p hp b

theorem restrict312 (h : elements278) (hi : Imaginary E) (hx : Nonrational x y) :
    scalarPoint312 x y := by
  intro m hm he I J M _ _ _ p hp b hb
  exact fromElements312 p h hi hx hm he hp b hb

theorem onePort312 (hi : Imaginary E) (hx : Nonrational x y) (hn : 0 < n)
    (he : Even n) (T : Family E) (hT : Wdata x y T) (hst : SlotStable x y T)
    (h : scalarPoint312 x y) :
    ∀ θ : ℝ, 0 < θ → ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (element249 d.mesh (outside307 (x/y) d.mesh) θ (Real.exp δ)) := by
  obtain ⟨p,hp,hmesh,hport,z,hz,_⟩ := installed311 d hi hx T hT hst hn he
  intro θ hθ
  obtain ⟨a,ha,hh⟩ := scalar312 p hp z (h n hn he _ _ _ p hp z hz) () 1 θ hθ
  rw [hport,hmesh] at hh
  refine ⟨a,ha,fun δ hδ => ?_⟩
  obtain ⟨gap,hg⟩ := hh δ hδ
  refine ⟨gap,fun B W => ?_⟩
  obtain ⟨t,ht,hw⟩ := hg B W
  refine ⟨t,ht,fun j hj => ?_⟩
  obtain ⟨k,hk,_,he'⟩ := hw j hj
  exact ⟨k,hk,he'⟩

/-- The interval statement used by the neutral consumer, at this
single stage. No alignment between labels is required. -/
def stageRuns312 (d : Presentation x y P S L n) (b : Stage d) : Prop :=
  ∀ (i : Option S) (σ : Gal(E/ℚ)) (η : ℝ), 0 < η →
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      runs276 (fun j => 0 < j ∧ atBand d b.family d.mesh i σ η (Real.exp δ) j)

open Read366

theorem interval312 {A : ℤ} {Z u : E} (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(Z-Z^2*u))
    (hi : Imaginary E) (hx : Nonrational x y) (hn : 0 < n) (he : Even n)
    (hd : d.Regular) (b : Stage d) (hb : inputs d b) (h : scalarPoint312 x y) :
    stageRuns312 d b := by
  intro i σ η hη
  cases i with
  | none =>
    exact marked309 d b.family d.mesh σ hA hz hu ha hn he hx hb.1 hb.2.1
      (partition184 d hd) (onePort312 d hi hx hn he b.family hb.1 hb.2.1 h) η hη
  | some i =>
    obtain ⟨a,hat,hh⟩ := scalar312 d hd b (h n hn he _ _ _ d hd b hb) i σ η hη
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
#print axioms Erdos366.Skeleton.Neutral.scalarPoint312
#print axioms Erdos366.Skeleton.Neutral.restrict312
#print axioms Erdos366.Skeleton.Neutral.onePort312
#print axioms Erdos366.Skeleton.Neutral.stageRuns312
#print axioms Erdos366.Skeleton.Neutral.interval312
