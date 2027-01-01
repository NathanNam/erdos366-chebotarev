import SK183Grid
import DMapRows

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


open Global366.GainLink.Packet Global366.GainLink Erdos366.Skeleton.ShortRows
open Erdos366.DMap MeasureTheory Finset

/-- The open-cell version of the mesh integral. No value of f at a
boundary of the mesh enters the answer. -/
theorem openMesh200 (D : Mesh) (f : ℝ → ℝ)
    (hc : ∀ m, m < D.N → ∀ u ∈ Set.Ioo (D.z m) (D.z (m+1)),
      f u = f ((D.z m + D.z (m+1))/2))
    (hz : ∀ u : ℝ, 0 < u → (u < D.z 0 ∨ D.z D.N < u) → f u = 0) :
    (∫ u in Set.Ioi (0:ℝ), f u/u^2) =
      ∑ m ∈ range D.N, f ((D.z m + D.z (m+1))/2) * (1/D.z m - 1/D.z (m+1)) := by
  let mid (m : ℕ) := (D.z m + D.z (m+1))/2
  let v (u : ℝ) := ∑ m ∈ range D.N,
    if u ∈ Set.Ico (D.z m) (D.z (m+1)) then f (mid m) else 0
  have cell (m : ℕ) (hm : m < D.N) (u : ℝ)
      (hu : u ∈ Set.Ico (D.z m) (D.z (m+1))) : v u = f (mid m) := by
    unfold v
    rw [sum_eq_single_of_mem m (mem_range.mpr hm), ite_eq_left hu]
    intro k hk hkm
    apply ite_eq_right
    intro hx
    rcases lt_or_gt_of_ne hkm with h | h
    · exact hx.2.not_ge ((D.increasing.monotoneOn (mem_range.mp hk) hm.le h).trans hu.1)
    · exact hu.2.not_ge ((D.increasing.monotoneOn hm (mem_range.mp hk).le h).trans hx.1)
  have left (m : ℕ) (hm : m < D.N) : v (D.z m) = f (mid m) :=
    cell m hm _ ⟨le_rfl,D.increasing hm.le hm (Nat.lt_succ_self m)⟩
  have off (u : ℝ) (hu : u ∉ Set.Ico (D.z 0) (D.z D.N)) : v u = 0 := by
    refine sum_eq_zero fun m hm => ite_eq_right fun hx => hu ?_
    have h := mem_range.mp hm
    exact ⟨(D.increasing.monotoneOn (Nat.zero_le _) h.le (Nat.zero_le _)).trans hx.1,
      hx.2.trans_le (D.increasing.monotoneOn h (show D.N ≤ D.N from le_rfl) h)⟩
  have ae : ∀ᵐ u : ℝ, u ∉ Set.range D.z := by
    apply ae_iff.mpr
    simpa only [not_not,Set.ofPred_mem_eq] using (Set.countable_range D.z).measure_zero (volume : Measure ℝ)
  have eq : (∫ u in Set.Ioi (0:ℝ), f u/u^2) = ∫ u in Set.Ioi (0:ℝ), v u/u^2 := by
    refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr ?_)
    filter_upwards [ae] with u hu hp
    apply congrArg (· / u^2)
    by_cases h : u ∈ Set.Ico (D.z 0) (D.z D.N)
    · obtain ⟨m,hm,hw⟩ := Component.mesh_cell D h
      rw [cell m hm u hw]
      exact hc m hm u ⟨lt_of_le_of_ne hw.1 (fun he => hu ⟨m,he⟩),hw.2⟩
    · rw [off u h]
      apply hz u hp
      by_cases hl : u < D.z 0
      · exact Or.inl hl
      · exact Or.inr (lt_of_le_of_ne (le_of_not_gt (fun ht => h ⟨le_of_not_gt hl,ht⟩))
          (fun he => hu ⟨D.N,he⟩))
  rw [eq,(Component.step_integral D v
    (fun m hm u hu => (cell m hm u hu).trans (left m hm).symm) (fun u _ => off u)).2]
  exact sum_congr rfl fun m hm => congrArg (· * (1/D.z m - 1/D.z (m+1)))
    (left m (mem_range.mp hm))

/-- The scalar offset is column zero of the symmetric block at every
frequency. Refine only its open cells, leaving every endpoint unrestricted. -/
theorem offsetMesh200 (D : Mesh) (_hn : 0 < n) (_he : Even n) (hD : partition d D) :
    (∑ m ∈ range D.N, (offsetOrder E n 1 ((D.z m + D.z (m+1))/2) : ℝ) *
      (1/D.z m - 1/D.z (m+1))) = R (offsetOrder E n) / (Module.finrank ℚ E : ℝ) := by
  have col (u : ℝ) : orders d none 1 u (0 : Fin (n+1)) = offsetOrder E n 1 u := by
    simp [orders,column,finalOrders,Orders.order,offsetOrder]
  have hk : 0 < Module.finrank ℚ E := Module.finrank_pos
  change _ = (∑ _g : Gal(E/ℚ), ∫ u in Set.Ioi (0:ℝ), (offsetOrder E n 1 u : ℝ)/u^2) /
    (Module.finrank ℚ E : ℝ)
  rw [sum_const,card_univ,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
    nsmul_eq_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
  symm
  apply openMesh200 D (fun u => (offsetOrder E n 1 u : ℝ))
  · intro m hm u hu
    rw [← col, ← col]
    exact congrArg Nat.cast (hD.2.2 1 m hm u hu _ (bandMid183 D hm) none (0 : Fin (n+1))).1
  · intro u hu ho
    rw [← col,hD.2.1 1 none (0 : Fin (n+1)) u hu ho,Nat.cast_zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.openMesh200
#print axioms Erdos366.Skeleton.Neutral.offsetMesh200
