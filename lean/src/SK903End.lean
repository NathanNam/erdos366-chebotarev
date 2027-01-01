import SK902End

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


open Erdos366.PacketCosts OAI.NumberTheory.Beal.WindowPrice Finset
open OAI.NumberTheory.Beal.WindowPrice.Pool
open OAI.NumberTheory.Beal.Mean
variable {D : Type} [Fintype D] (I : D → Band)

theorem remove903 {f : Factor → ℝ} (hf : Mean.Bdd f) {c : ℝ} (L : ℝ)
    (h : ∃ᶠ n : ℕ in atTop, ∀ g : Factor,
      ∑ i : Simplex901 D n, (g * scale901 I i.val).val * f (g * scale901 I i.val) ≤
        (∑ i : Simplex901 D n, (g * scale901 I i.val).val) * c + g.val*(L*shellMass901 I n)) :
    dilation f ≤ c := by
  by_contra! hn
  have ht : Tendsto (fun n => c + |L*shellMass901 I n|) atTop (𝓝 c) := by
    simpa only [mul_zero,abs_zero,add_zero] using ((vanish902 I).const_mul L).abs.const_add c
  obtain ⟨N,hN,hc⟩ := (h.and_eventually (ht.eventually (gt_mem_nhds hn))).exists
  apply hc.not_ge
  let o : Simplex901 D N := ⟨fun _ => 0,by simp [degree901]⟩
  have : Nonempty (Simplex901 D N) := ⟨o⟩
  apply dilation_le hf (fun i : Simplex901 D N => scale901 I i.val)
  intro g
  exact (hN g).trans (by
    rw [mul_add]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (le_abs_self _) g.property.le).trans
      (mul_le_mul_of_nonneg_right (root901 I N g) (abs_nonneg _))))

variable {K : Type} [Field K] [NumberField K]
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {e : K →+* F} {S₀ : Gauss.System e} (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X} (T U : Test K A)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)

theorem endpoint903 (sys : WindowPrice.System K) (hc : Represents sys (Z.coldLab v₀))
    (hw : sys.W = (realFrame Z v₀).W)
    {c : ℝ} (L : ℝ)
    (h : ∃ᶠ n : ℕ in atTop, ∀ g : Factor,
      ∑ i : Simplex901 D n, (g * scale901 I i.val).val *
        gap389 Z v₀ T U V hk (g * scale901 I i.val) ≤
        (∑ i : Simplex901 D n, (g * scale901 I i.val).val) * c + g.val*(L*shellMass901 I n)) :
    ∑ v ∈ V, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) ≤
      sys.C.cost U - sys.C.cost T + c := by
  have hl := remove903 I (bdd389 Z v₀ T U V hk) L h
  rw [price389 Z v₀ T U V hk sys hc hw] at hl
  exact sub_le_iff_le_add'.mp hl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.remove903
#print axioms Erdos366.Skeleton.Neutral.endpoint903
