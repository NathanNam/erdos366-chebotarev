import SK1553End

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


open scoped BigOperators Asymptotics
open Global366.GainLink.Packet
set_option maxHeartbeats 7200000
set_option maxRecDepth 22000

def R1586 (E : Type) [Field E] [NumberField E] (G : ℕ) :=
  (Module.finrank ℚ E:ℝ) * ((G:ℝ)^(1/8:ℝ) + Real.log 2 + 7)

theorem bounds1586 (E : Type) [Field E] [NumberField E] :
    (∀ G : ℕ, 0 ≤ R1586 E G) ∧
      R1586 E =O[atTop] (fun g : ℕ => (g:ℝ)^(1/4:ℝ)) := by
  have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hn (G : ℕ) : 0 ≤ R1586 E G := by
    unfold R1586
    positivity
  refine ⟨hn,Asymptotics.IsBigO.of_bound ((Module.finrank ℚ E:ℝ)*10) ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with G hG
  have h : 1 ≤ (G:ℝ) := by exact_mod_cast hG
  have hu : (G:ℝ)^(1/8:ℝ) ≤ (G:ℝ)^(1/4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h (by norm_num)
  have hl : 1 ≤ (G:ℝ)^(1/4:ℝ) := Real.one_le_rpow h (by norm_num)
  have hv := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  rw [Real.norm_of_nonneg (hn G),Real.norm_of_nonneg (by positivity),R1586,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu,hl,hv]) (Nat.cast_nonneg _)

variable (sys : WindowPrice.System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  {cap W₀ : ℝ} (t : List (Move1493Wide d G cap)) (a : Array1497Wide d p₀ t W₀)
  (i : Move1493Wide d G cap)

omit [IsGalois ℚ E] in
theorem separate1586 (l : ℕ) :
    let u := fun z : Fin a.p.A × Fin (Count d) => a.p.floor z.1 + i.h z.2
    let b := (𝔼 z, u z) - radius203 G cap
    let lo : Fin a.p.A × Fin (Count d) → ℝ := fun _ => b
    let q := asFactors1497Wide d p₀ pr t a
    let v := fun z : Fin a.p.A × Fin (Count d) => q.width l z.1 + selectedWidth187 d p₀ G i.M z.2
    let I := cells229 (XZ d a.p) (Fin (Count d))
    let f := value228 (XZ d a.p) sys pr l i.M (debit228 d a.p id sys pr l)
    let F := linear203 (tariff1493 d a.p p₀ i.M (q.width l)) 0
    (∀ o : I ≃ Fin (Fintype.card I),
      (∀ x y, rank1543 d p₀ t a x.1 < rank1543 d p₀ t a y.1 → o x < o y) →
      Antitone (fun k => u (o.symm k).1) →
      ∃ w : FinPlace E, step229 (XZ d a.p) i.M pr l w o lo (u ⊔ lo) v (R1586 E G) 2) →
    f (u ⊔ lo) - f lo ≤ F (u ⊔ lo) - F lo +
        ((Count d:ℝ)*R1586 E G) * (𝔼 z, ((u ⊔ lo) z - lo z)) + (Count d:ℝ)*2 :=
  sweep1543 d sys p₀ pr t a i l (R1586 E G) 2

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.R1586
#print axioms Erdos366.Skeleton.Neutral.bounds1586
#print axioms Erdos366.Skeleton.Neutral.separate1586
