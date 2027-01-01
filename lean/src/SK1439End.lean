import SK1438End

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
def raw1439 {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ)
    (T : Test1162 E) (X : List (Exact1162 T)) (a : ℝ) (δ : Fin T.m → ℝ) (g : Factor) :
    Read L.series (fun _ => env1162 T) :=
  let body : Read L.series (fun _ => env1162 T) :=
    (T.body.map fun t => (Read.tap (g.val⁻¹ • (t.1 - up a)) (Y := fun _ => T.X)
      (fun _ => t.2) : Read L.series (fun _ => env1162 T))).toFinset.sup id
  let taps : Read L.series (fun _ => env1162 T) :=
    (T.taps.map fun t => ((Probe.mask (I := t.c.I) (X := fun _ => t.Y)
      t.c.J 0 (up (max 0 ((t.h - a)/g.val)))).read (fun _ => t.f) :
      Read L.series (fun _ => env1162 T))).toFinset.sup id
  let lattice : Read L.series (fun _ => env1162 T) :=
    (X.map fun y => ((Probe.mask (I := y.c.I)
      (X := fun j => Fin y.rank → ZMod (SectorTap.seq L.U j))
      y.c.J 0 (up (max 0 ((y.h-a)/g.val)))).read
        (fun _j x i => (y.x x i : ZMod (SectorTap.seq L.U _j))) :
      Read L.series (fun _ => env1162 T))).toFinset.sup id
  let windows : Read L.series (fun _ => env1162 T) :=
    univ.sup fun i => (T.w i).read L ((T.band i).scale g.val g.property) ((T.h i - a)/g.val)
      ((T.w i).slope v κ + δ i)
  body ⊔ taps ⊔ lattice ⊔ windows

theorem standard1439 (X : List (Exact1162 T)) (a : ℝ) (δ : Fin T.m → ℝ)
    [L.WindowLaws] (g : Factor) :
    Asymptotic.const L.U (st (raw1439 L T X a δ g).cost) = (raw1439 L T X a δ g).cost := by
  obtain ⟨I,hI⟩ := (env1162 T).typed_exists
  obtain ⟨H,hH,hb,ht,hx,hw⟩ := roof1390 T v κ X a δ I
  let P : Read L.series (fun _ => env1162 T) :=
    Read.tap (up (H/g.val)) (fun _ => id)
  have h : (raw1439 L T X a δ g) ≤ P → Asymptotic.const L.U
      (st (raw1439 L T X a δ g).cost) = (raw1439 L T X a δ g).cost := by
    intro hs
    have hc := Read.cost_mono hs
    unfold P at hc
    rw [Read.cost_tap_drift (div_nonneg hH g.property.le),mk_const] at hc
    exact const_st_of_nonneg (raw1439 L T X a δ g).cost_nonneg hc
  apply h
  unfold P raw1439
  refine sup_le (sup_le (sup_le (Finset.sup_le ?_) (Finset.sup_le ?_))
    (Finset.sup_le ?_)) (Finset.sup_le ?_)
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    refine identity1390 T L hI (fun _ => t.2) ?_
    intro r hr
    rw [temp_smul,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hb t ht r hr) (inv_nonneg.mpr g.property.le)
  · intro p hp
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact mask1390 T L hI t.c (fun _ => t.f) (fun _ => t.typed)
      (max_le (div_nonneg hH g.property.le) (div_le_div_of_nonneg_right (ht t hm) g.property.le))
  · intro p hp
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    let e := fun j (u : Fin t.rank → ℤ) (i : Fin t.rank) => (u i : ZMod (SectorTap.seq L.U j))
    exact mask1390 T L hI t.c (fun j x => e j (t.x x)) (fun j => t.typed.post (e j))
      (max_le (div_nonneg hH g.property.le) (div_le_div_of_nonneg_right (hx t hm) g.property.le))
  · intro i _
    refine ((T.w i).read_le_tap_top L (d:=H/g.val) ?_).trans
      (identity1390 T L hI (fun _ => (T.w i).x) (by simp))
    intro r hr
    have hu := div_le_div_of_nonneg_right
      (hw i _ (((T.band i).mem_scale g.val g.property).mp hr)) g.property.le
    rw [add_div,div_div_eq_mul_div,div_right_comm (_ * g.val) r g.val,
      mul_div_cancel_right₀ _ g.property.ne'] at hu
    exact hu



end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raw1439
#print axioms Erdos366.Skeleton.Neutral.standard1439
