import SK313Apply
import SK312End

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

open Read366

/-- The 8.8 conclusion at the actual stage, using only the residual
scalar directions at this point. -/
theorem neutral313 {A : ℤ} {Z u : E} (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(Z-Z^2*u))
    (hi : Imaginary E) (hx : Nonrational x y) (hn : 0 < n) (he : Even n)
    (hd : d.Regular) (b : Stage d) (hb : inputs d b) (h : scalarPoint312 x y) :
    ∀ᶠ D : ℝ in atTop, ∀ t : Option S → ℝ, gaps d b D t →
    ∀ᶠ U : ℝ in atTop, high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G), calibrated d b U sys q →
      (∀ᶠ g : ℕ in atTop, groupedAt175 d (q g) sys) → neutralAt d b t U sys q := by
  have hr := interval312 d hA hz hu ha hi hx hn he hd b hb h
  filter_upwards [supply211 E hi x y hx n hn he P S L d hd b hb] with w hw
  intro t ht
  filter_upwards [hw t ht] with U hU
  intro hh sys q hc hpf
  unfold neutralAt
  filter_upwards [hU hh sys q hc hpf,floors d q hc.2.1.1,hpf] with G hG hf hg
  intro hready l hl hle
  exact complete177 d b t U (q G) l sys hg
    (tiles313 d b t U (q G) l sys hr hb ht hf (hG hready l hl hle))

theorem graph313 {A : ℤ} {Z u : E} (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(Z-Z^2*u))
    (b : Stage d) (hc : selected74) (hrows : scalarPoint312 x y)
    (hi : Imaginary E) (hxy : Nonrational x y) (hn0 : 0 < n) (he : Even n)
    (hd : d.Regular) (hb : inputs d b)
    (hdet : determinantSum d b) (hplan : rowBounds d b) : graphRR d b := by
  apply graphRowsSelected d b hb.2.2.2.2.2 hdet
  obtain ⟨D₀,h⟩ := hplan
  have hh := neutral313 d hA hz hu ha hi hxy hn0 he hd b hb hrows
  obtain ⟨D,hD,huse⟩ := ((eventually_gt_atTop (max 0 D₀)).and hh).exists
  obtain ⟨t,ht⟩ := gapChoice d b D
  have g (z : ℝ) (hz : z ≤ D) : gaps d b z t :=
    fun i w hw => ⟨hz.trans_lt (ht i w hw).1, (ht i w hw).2⟩
  have hg := g 0 ((le_max_left _ _).trans hD.le)
  obtain ⟨U₀,tail⟩ := h t (g _ ((le_max_right _ _).trans hD.le))
  obtain ⟨U,hu,hcap,hq⟩ :=
    ((eventually_gt_atTop U₀).and ((capChoice d b t).and (huse t ht))).exists
  obtain ⟨sys,hp,q,hcommon,hpf,htests⟩ :=
    hc E hi x y hxy n hn0 he P S L d hd b.rows hb.2.2.2.1.2.2
      b.xOrd b.yOrd b.pr U hcap.1
  have hcal : calibrated d b U sys q := ⟨hp,hcommon,htests⟩
  exact ⟨t,U,sys,q,hg,hcap,hcal,hq hcap sys q hcal hpf,
    bothDepths89 d b t U hb hg hcap sys q hcal,tail U hu hcap sys q hcal⟩



end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.neutral313
#print axioms Erdos366.Skeleton.Neutral.graph313
