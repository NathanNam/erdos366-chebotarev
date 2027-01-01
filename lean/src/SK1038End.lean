import SK1037End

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


open Finset Real Sensor Profile Asymptotic ScaledModel MeasureTheory
attribute [local instance] Cone.costs
variable {K D U : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} (L : ScaledModel v κ) (I : Sector) [Fintype D] [Fintype U]
    (P : Finset Nat.Primes) (h : U → ℝ) (r : D → ℝ → ℝ)
set_option maxHeartbeats 2400000
set_option maxRecDepth 35000

def baseline1038 (m : L.I) :=
  I.mass * log (Nat.card (letters996 P (L.b m))) * (∑ k, h k) +
    ∑ i, ∫ t, r i t ∂(L.lab m).μ I (L.b m)

theorem baselinePrice1038 :
    Asymptotic.mk L.U (fun j => baseline1038 L I P h r j.1) =
    Asymptotic.mk L.U (fun j => I.mass * (∑ p : P, log (size995 p.val (L.b j.1))) *
      ∑ k, h k) + ∑ i, toll L I (r i) := by
  unfold baseline1038 toll
  simp only [count999]
  rw [Asymptotic.mk_add,Asymptotic.mk_sum]

variable {T X : L.ι → Type} [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] {A : ∀ j, Env (X j)}

theorem extract1038 (Γ Δ : ProbeCalculus.Internal.Ctx L.series T)
    (q : ∀ j, Body (L.series.lab j) (T j × (U → alphabet998 L P j)))
    (W : Read L.series A) (p : ∀ j, T j → X j) (E : ℝ)
    (hb : (rawBill1009 L.series I (alphabet998 L P) h Γ.b q Γ.A - Γ.price) -
        (Asymptotic.mk L.U (fun j => I.mass * (∑ a : P, log (size995 a.val (L.b j.1))) *
          ∑ k, h k) + ∑ i, toll L I (r i)) - Δ.eval W p ≤ Asymptotic.const L.U E) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in L.u, ∀ᶠ z in LocalModel.U L.B,
      sensor1037 I (alphabet998 L P) h Γ q (m,z) - baseline1038 L I P h r m -
        window1037 Δ W p (m,z) ≤ E + ε := by
  rw [← sensorPrice1037, ← baselinePrice1038, ← windowPrice1037, ← Asymptotic.mk_const,
    ← Asymptotic.mk_sub, ← Asymptotic.mk_sub] at hb
  exact fun ε he => L.eventually_iff.mp (Asymptotic.mk_le.mp hb ε he)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.baseline1038
#print axioms Erdos366.Skeleton.Neutral.baselinePrice1038
#print axioms Erdos366.Skeleton.Neutral.extract1038
