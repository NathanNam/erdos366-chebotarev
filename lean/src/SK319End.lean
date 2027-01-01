import SK319Choose
import SK318End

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
theorem neutral319 {A : ℤ} {Z u : E} (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(Z-Z^2*u))
    (hi : Imaginary E) (hx : Nonrational x y) (hn : 0 < n) (he : Even n)
    (hd : d.Regular) (b : Stage d) (hb : inputs d b) (h : remaining312 d hd b) :
    ∀ᶠ D : ℝ in atTop, ∀ t : Option S → ℝ, gaps d b D t →
    ∀ᶠ U : ℝ in atTop, high d b t U →
    ∀ (sys : WindowPrice.System E) (q : ∀ G : ℕ, Plan d G), calibrated d b U sys q →
      (∀ᶠ g : ℕ in atTop, groupedAt175 d (q g) sys) → neutralAt d b t U sys q := by
  have hr := ownRows318 d hA hz hu ha hx hn he hd b hb h
  filter_upwards [supply211 E hi x y hx n hn he P S L d hd b hb] with w hw
  intro t ht
  filter_upwards [hw t ht] with U hU
  intro hh sys q hc hpf
  unfold neutralAt
  filter_upwards [hU hh sys q hc hpf,floors d q hc.2.1.1,hpf] with G hG hf hg
  intro hready l hl hle
  exact complete177 d b t U (q G) l sys hg
    (tiles313 d b t U (q G) l sys hr hb ht hf (hG hready l hl hle))

theorem graph319 {A : ℤ} {Z u : E} (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(Z-Z^2*u))
    (b : Stage d) (hc : selected74)
    (hi : Imaginary E) (hxy : Nonrational x y) (hn0 : 0 < n) (he : Even n)
    (hd : d.Regular) (hb : inputs d b) (hrows : remaining312 d hd b)
    (hdet : determinantSum d b) (hplan : rowBounds d b) : graphRR d b := by
  apply graphRowsSelected d b hb.2.2.2.2.2 hdet
  obtain ⟨D₀,h⟩ := hplan
  have hh := neutral319 d hA hz hu ha hi hxy hn0 he hd b hb hrows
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



open Erdos366.Skeleton.ShortRows Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal
open Read366 Profile366 Fontaine93
set_option maxHeartbeats 9500000
set_option maxRecDepth 9000
set_option exponentiation.threshold 600

theorem stageLimit319 {A : ℤ} {Z u : E} (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(Z-Z^2*u))
    (hi : Imaginary E) (hx : Nonrational x y) (hn : 0 < n) (he : Even n)
    (hd : d.Regular) (T : Family E) (hw : Wdata x y T) (hs : SlotStable x y T)
    (Y : System E (Module.finrank ℚ E) n) (hY : d.ExactFamily Y T)
    (hc : selected74) (hr : ∀ b : Stage d, inputs d b → remaining312 d hd b) (ho : EachStage (@Old)) :
    d.Weighted Y T := by
  apply (d.byLength_iff Y he).mp
  intro t ht'
  have ht := d.positive_bound t ht'
  obtain ⟨s,h⟩ := stageExistence E hi x y hx T hw hs n hn he P S L d hd Y hY t ht
  have hrr (k : ℕ) : graphRR d (s k) := by
    have hb := h.admissible d T Y t s hw hs hY k
    apply graph319 d hA hz hu ha (s k) hc hi hx hn he hd hb (hr _ hb)
      (determinantStages E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)
    exact sameTail d (s k)
      (prior E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)
      (exchange198 E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)
      (coldStages E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)
      (zeroStages E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)
      (ho E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)
      (priceStages E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)
      (feeStages E hi x y hx T hw hs n hn he P S L d hd Y hY t ht s h k)


  exact (d.positive_iff Y T t).mp
    (removeScale d T Y t s hn he hw ht h hrr (realizedBlocks d T Y t s h)
      (realizedFlags d T Y t s h))

theorem budget319 {A : ℤ} {Z u : E} (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (ha : x/y = (1-u)/(Z-Z^2*u))
    (hi : Imaginary E) (hx : Nonrational x y) (hp : usable319 x y)
    (hc : selected74) (ho : EachStage (@Old))
    (T : Family E) (hw : Wdata x y T) (hs : Stable x y T) :
    GainLink.charge T ≤ GainLink.allowance x y + 0.051 := by
  obtain ⟨m,hm,he,I,J,M,_,_,_,p,hd,hb,h⟩ := hp
  obtain ⟨Y,hY⟩ := p.exact_family hw
  exact p.comparison Y hi hx hw (p.represents hY) hm he
    (stageLimit319 p hA hz hu ha hi hx hm he hd T hw ((slotStable_iff hx).mpr hs) Y hY hc h ho) hb

theorem comparison319 (hc : selected74) (hr : marked319) (ho : EachStage (@Old)) :
    Comparison200 := by
  intro a F _ _ _ e u S hi
  dsimp only
  obtain ⟨ha,_,_,_,_,hz,hu,hne,hoff⟩ := hi
  have hn := nonrational hne
  have hI := cover_imaginary hz
  have hA : -(a:ℤ) ≤ -(2^60) := neg_le_neg (by exact_mod_cast ha)
  obtain ⟨T,ht,he,_⟩ := grid_maximum hn S
  rw [← he,relaxedTarget]
  have h0 : 0 ≤ tail200 a := le_max_left ..
  by_contra! hf
  obtain ⟨U,hw,hs,hg⟩ := stable_extension_excess hn hoff ht (by linarith only [hf,h0])
  obtain ⟨K,_,_,_,_,_,hi',hb⟩ := hr F hI _ _ hn _ hA _ _ hz hu rfl
  obtain ⟨V,hv,hsv,hcharge⟩ := family_lift K localTransport hn hw hs
  have hZ : (incl F K (fixedZ F))^2 + incl F K (fixedZ F) + 1 = 0 := by
    simpa using congrArg (incl F K) hz
  have hU : FullPoly ((-(a:ℤ):ℤ):K) (incl F K u) = 0 := by
    simpa [FullPoly,map_ofNat] using congrArg (incl F K) hu
  have hh := budget319 hA hZ hU (by simp) hi' (nonrational_lift K hn) hb hc ho V hv hsv
  rw [hcharge,allowance_lift] at hh
  unfold GainLink.charge GainLink.allowance at hh
  linarith only [hf,hg,h0,hh]


theorem upward4Packet (hc : selected74) (hr : marked319) (ho : EachStage (@Old))
    (scan : Erdos366Paper.HypothesisB) : Erdos366Paper.NoSolution :=
  finish_direct (comparison319 hc hr ho) scan

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.neutral319
#print axioms Erdos366.Skeleton.Neutral.graph319
#print axioms Erdos366.Skeleton.Neutral.stageLimit319
#print axioms Erdos366.Skeleton.Neutral.budget319
#print axioms Erdos366.Skeleton.Neutral.comparison319
#print axioms Erdos366.Skeleton.Neutral.upward4Packet
