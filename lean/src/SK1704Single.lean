import SK1652End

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


open Set OAI.NumberTheory.Beal.Profile Erdos366.Rho Erdos366.Sep Erdos366.Raise
open OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Action Erdos366.Cyclic
open scoped NumberField
set_option maxHeartbeats 1250000
set_option maxRecDepth 14500

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) {D T : Z.ι → Type}
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] {A : ∀ i, Env (D i)}
    [∀ i, Finite (T i)] [∀ i, Nonempty (T i)] {B : ∀ i, Env (T i)}
    {e : ∀ i, T i → D i} (he : ∀ᶠ i in Z.U, (B i).Local (A i) (e i))
    {b : Set ℝ} {H h w : ℝ} (d₀ : ℝ)
include he

theorem residue1704 {Y : Z.ι → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {I : Sector} (hh : 0 ≤ h) (hw : h ≤ w) (hwH : w ≤ H)
    {z : ∀ i, D i → Y i} (hz : ∀ᶠ i in Z.U, (A i).Typed I (z i)) :
    let R : ℝ → Read Z.series B := fun x => Read.tap (up x) (fun i y => z i (e i y))
    let p := Probe.tap (L := Z.series) (I := I) (X := Y) (up (d₀+H/2+(w-h)/2))
    Read.Interp (1/2) (R (d₀+w)) (R (d₀+(H-h))) ((p.read z : Read Z.series A).comap e) := by
  intro R p
  have hmid := segment_joint (θ := 1/2) (by constructor <;> norm_num)
    (tap1652 Z d₀ A hh hw hwH z).1
  have h := hmid.interp.comap he
  rw [Read.comap_tap he,Read.comap_tap he] at h
  unfold p
  rw [Probe.read_tap hz]
  exact h

theorem jet1704 (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    {S₀ I : Sector} (hS : S₀ ≤ I) (c₀ : ℝ) {a L₀ m n₀ : ℕ}
    (hκ : 0 < κ) (hm : L₀ < m) (hn : 1 ≤ n₀) (hL : 0 < L₀) (hl : a+n₀-1 ≤ L₀)
    (hb : IsBand b) (hh : 0 ≤ h) (hw : h ≤ w) (hwH : w ≤ H)
    (hT : Admissible b (Erdos366.Rho.top v.resPrime n₀ L₀ m) (rise 0 (d₀+H) b))
    {z : ∀ i, D i → ModO E (v.resPrime.val^L₀)} (hz : ∀ᶠ i in Z.U, (A i).Typed I (z i)) :
    let p := fun x => (arithmetic Z S₀ ι σ 0 a L₀ m (rise 0 x b)).focus I (up c₀)
    let R : ℝ → Read Z.series B := fun x => (p x).read (fun i y => z i (e i y))
    Read.Interp (1/2) (R (d₀+w)) (R (d₀+(H-h)))
      (((p (d₀+H/2+(w-h)/2)).read z : Read Z.series A).comap e) := by
  intro p R
  have hmid := segment_joint (θ := 1/2) (by constructor <;> norm_num)
    (jet1652 Z d₀ ι σ hS c₀ hκ hm hn hL hl hb hh hw hwH hT hz).1
  have h := hmid.interp.comap he
  rw [Read.comap_read he hz,Read.comap_read he hz] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residue1704
#print axioms Erdos366.Skeleton.Neutral.jet1704
