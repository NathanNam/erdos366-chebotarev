import SK1389End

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


open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 9600000
set_option maxRecDepth 78000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

open Asymptotic
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

/-- All body sites, taps and band lids fit below a single height in reporting units. -/
theorem roof1390 (v : FinPlace K) (κ : ℝ) (X : List (Exact1162 T))
    (a : ℝ) (δ : Fin T.m → ℝ) (I : Sector) :
    ∃ H : ℝ, 0 ≤ H ∧
      (∀ p ∈ T.body, ∀ r ∈ I, temp r (p.1 - up a) ≤ H) ∧
      (∀ p ∈ T.taps, p.h - a ≤ H) ∧
      (∀ p ∈ X, p.h - a ≤ H) ∧
      ∀ i, ∀ r ∈ T.band i, T.h i - a + ((T.w i).slope v κ + δ i)/r ≤ H := by
  have hb : ∀ᶠ H : ℝ in atTop, ∀ p : ↥T.body.toFinset, ∀ r ∈ I,
      temp r (p.val.1 - up a) ≤ H := by
    refine eventually_all.mpr fun p => ?_
    obtain ⟨b,hb⟩ := I.isCompact.bddAbove_image (continuous_temp (p.val.1 - up a)).continuousOn
    filter_upwards [eventually_ge_atTop b] with H hH r hr using
      (hb (Set.mem_image_of_mem _ hr)).trans hH
  have ht : ∀ᶠ H : ℝ in atTop, ∀ p : ↥T.taps.toFinset, p.val.h - a ≤ H :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have hx : ∀ᶠ H : ℝ in atTop, ∀ p : ↥X.toFinset, p.val.h - a ≤ H :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have hw : ∀ᶠ H : ℝ in atTop, ∀ i, ∀ r ∈ T.band i,
      T.h i - a + ((T.w i).slope v κ + δ i)/r ≤ H := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨b,hb⟩ := ((T.band i).window_lid 0 (T.h i - a) ((T.w i).slope v κ + δ i)).bdd
    filter_upwards [eventually_ge_atTop b] with H hH r hr
    specialize hb r ((T.band i).mem_pos hr)
    rw [Band.lid_of_mem _ _ _ _ hr] at hb
    exact (le_max_right ..).trans (hb.trans hH)
  obtain ⟨H,h,hb',ht',hx',hw'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hb.and (ht.and (hx.and hw)))).exists
  exact ⟨H,h,fun p hp => hb' ⟨p,List.mem_toFinset.mpr hp⟩,
    fun p hp => ht' ⟨p,List.mem_toFinset.mpr hp⟩,
    fun p hp => hx' ⟨p,List.mem_toFinset.mpr hp⟩,hw'⟩

theorem identity1390 {I : Sector} (hI : (env1162 T).Typed I id)
    {Y : L.ι → Type} (f : ∀ i, T.X → Y i) {s : Plane} {b : ℝ}
    (h : ∀ r ∈ I, temp r s ≤ b) :
    (Read.tap s f : Read L.series (fun _ => env1162 T)) ≤ Read.tap (up b) (fun _ => id) := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ht := (World.sees_tap.mp hx).2
  refine World.sees_tap.mpr ⟨hx.assigns,(ht.map f).cool_on ?_ (by simpa only [temp_up] using h)⟩
  exact hx.assigns.typed (.of_forall fun i => hI.post (f i))

theorem mask1390 {I : Sector} (hI : (env1162 T).Typed I id) (c : Cut)
    {Y : L.ι → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    (f : ∀ i, T.X → Y i) (hf : ∀ i, (env1162 T).Typed c.I (f i))
    {h b : ℝ} (hb : max 0 h ≤ b) :
    ((Probe.mask (I := c.I) (X := Y) c.J 0 (up (max 0 h))).read f :
       Read L.series (fun _ => env1162 T)) ≤ Read.tap (up b) (fun _ => id) := by
  refine (Probe.read_mono (.of_forall hf) (Probe.mask_le_tap c.le (by simp))).trans ?_
  rw [Probe.read_tap (.of_forall hf)]
  exact identity1390 T L hI f (fun r _ => (temp_up r _).le.trans hb)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.roof1390
#print axioms Erdos366.Skeleton.Neutral.identity1390
#print axioms Erdos366.Skeleton.Neutral.mask1390
