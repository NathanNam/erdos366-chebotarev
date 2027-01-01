import SK1576Guard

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


open Global366.GainLink.Packet
open Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.DriftGate Erdos366.QuotientTerm Erdos366.CoordinateGate Erdos366.MarkerGate
open Erdos366.RingGate Erdos366.Product
open MeasureTheory Set
open scoped NumberField BigOperators
set_option maxHeartbeats 550000
set_option maxRecDepth 18000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ) (g : Gal(E/ℚ))

theorem markerBatch1576 (D : Band) (w f : L → ℕ) (lo hi : L → ℝ)
    (U H : ℝ) (k : ℕ) {I : Sector} {t : Tree L Unit}
    (hκ : 0 < κ) (hH : 0 ≤ H) (hU : H ≤ U/3^depth t)
    (height : U/3^depth t ≤ (G:ℝ)^300)
    (ord : Ordered I t) (down : Downward G t f)
    (count : k ≤ Erdos366.CoordinateGate.total w t) (size : Erdos366.CoordinateGate.total w t ≤ max 1 (Fintype.card L))
    (cover : ∀ i, 0 < w i → 0 < lo i ∧ Icc (D.lo*κ) (D.hi*κ) ⊆ Icc (lo i) (hi i)) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ ∀ r s : ℕ,
    max 1 (Fintype.card L) + N - 1 ≤ r → r < s → N ≤ v.resPrime.val^(s-r) →
    D.hi*H ≤ top v.resPrime N r s ∧
    ∀ {δ : 𝓞 E} {Ω : World Z.series}
      {A : L → Set (Fin (batch G) → 𝓞 E)} [∀ i, Finite ↥(A i)]
      (M : L → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
      (X : ∀ i, Ω.Val (fun _ => ↥(A i))) (z : Ω.Val (fun _ => Extension (batch G) δ)),
      Leaves (fun B i => Marked Z (incl v) g Ω B (w i) (1/(2:ℝ)^f i)
        (lo i) (hi i) (Real.exp (-((Real.log G)^2))) U (X i)) t →
      Ω.Typed (rootSector t) z →
      Erdos366.ImageGate.Through Ω I t (fun i => letter δ (M i) Ω (X i)) z ((G:ℝ)^300) →
      ∀ b, HasCell211 Z (rootSector t) g k r s D.lo D.hi H Ω
        (fun j u => coeff1501 δ b (z j u)) := by
  let ε := Real.exp (-((Real.log G)^2))
  let cost := fun i => (1/(2:ℝ)^f i*hi i*Real.exp ε/κ)*U
  obtain ⟨n,hn,budgets⟩ := precision v.resPrime (D.hi*U) cost
  filter_upwards [eventually_ge_atTop n] with N hN
  refine ⟨hn.trans hN,?_⟩
  intro r s hr hs hp
  obtain ⟨root,leaf⟩ := (budgets N hN r).2 s hp
  have hJ : 1 ≤ max 1 (Fintype.card L) := le_max_left _ _
  have h0 : 0 ≤ U/3^depth t := hH.trans hU
  have h0' : 0 ≤ U := by
    simpa only [zero_mul] using (le_div_iff₀ (by positivity : 0 < (3:ℝ)^depth t)).mp h0
  have ht : D.hi * (U/3^depth t) ≤ top v.resPrime N r s :=
    le_trans (mul_le_mul_of_nonneg_left
      (div_le_self h0' (one_le_pow₀ (by norm_num))) (D.pos.trans D.lt).le) root
  refine ⟨(mul_le_mul_of_nonneg_left hU (D.pos.trans D.lt).le).trans ht,?_⟩
  intro δ Ω A inst M X z mark typed through b
  have hb := Erdos366.MarkerFee.batch_positive G
  have coeff_eq (x : Extension (batch G) δ) : coeff1501 δ b x = coeff hb δ b x := by
    obtain ⟨y,rfl⟩ := (complete_basis hb δ).2 x
    rw [coeffVector1501,read_vector]
  unfold HasCell211
  simp only [coeff_eq]
  refine World.Has.mono ?_ (guard1576 Z g (rootSector t) D hκ hJ (hn.trans hN)
    hr hs size count hH hU ht)
  have root' : (D.hi*κ/κ)*U ≤ top v.resPrime N r s := by
    rwa [mul_div_cancel_right₀ _ hκ.ne']
  have deliver := literal_coordinates (hd := hb) (x := fun i => letter δ (M i) Ω (X i))
    (ι := incl v) (σ := g) hκ hJ (hn.trans hN) hr hs
    (mul_pos D.pos hκ) (mul_le_mul_of_nonneg_right D.lt.le hκ.le) h0' root'
    height ord size down cover (pass_leaves (by
      intro B i reading
      exact matrix_input hb δ (M i) hκ hJ (hn.trans hN) hr hs h0'
        (by positivity) (fun pos => ⟨(cover i pos).1,leaf i⟩) reading) mark) typed through b
  simpa only [mul_div_cancel_right₀ _ hκ.ne'] using deliver

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markerBatch1576
