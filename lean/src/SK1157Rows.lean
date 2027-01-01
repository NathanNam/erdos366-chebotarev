import SK1157Scale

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


open Real Finset WindowPrice
set_option maxHeartbeats 6200000
set_option maxRecDepth 53000
variable (p : Plan d G) (l : L) (g : Gal(E/ℚ)) (A B : Band)

def log1157 (a : Fin p.A) (i : ↥d.positiveMass) (l' : L) :=
  let t := Real.sqrt (1 + rmsCap d p a i l' ^ 2)
  log (t^2 + jointConstant * t)

theorem row1157 (hne : A ≠ B) (i : ↥d.positiveMass) (a : Fin p.A)
    (hu : p.current i = {(l,g,A), (l,g,B)}) :
    let u := reciprocal d p (l,g,A)
    let w := reciprocal d p (l,g,B)
    currentCharge d p a i l = (p.tag l).mass * batch G *
      two1157 u.1 u.2 w.1 w.2 (log1157 d p a i l) := by
  intro u w
  let j : L × Gal(E/ℚ) × Band := (l,g,A)
  let k : L × Gal(E/ℚ) × Band := (l,g,B)
  let U : Labels E L := {j,k}
  have hj : j ≠ k := by simp [j,k,hne]
  have hf : (p.current i).filter (fun z => z.1 = l) = U := by
    rw [hu]
    simp [U,j,k]
  have ht : U.Nonempty := ⟨j,mem_insert_self ..⟩
  have hc : U.card = 2 := by simp [U,hj]
  let r := (rawOne u + rawOne w - (rawBetween u w + rawBetween w u)/2)/2
  have he (φ : E →+* ℂ) : rawAt d p U φ = r := by
    have he₁ : j.2.1 = k.2.1 := rfl
    simp only [rawAt,U,sum_insert (show j ∉ ({k} : Labels E L) from by simp [hj]),
      sum_singleton,hj,Ne.symm hj,he₁,↓reduceIte,zero_add,add_zero]
    rfl
  have ha : (∑ φ : E →+* ℂ, rawAt d p U φ) / Module.finrank ℚ E = r := by
    rw [← NumberField.Embeddings.card E ℂ,← card_univ,← expect_eq_sum_div_card]
    simp only [he,Fintype.expect_const]
  unfold currentCharge
  rw [hf]
  dsimp only
  rw [ite_eq_left ht,hc,ha]
  have hs : (∑ z ∈ U, ((reciprocal d p z).2 - (reciprocal d p z).1)) =
      (u.2-u.1) + (w.2-w.1) := by
    rw [show U = insert j ({k} : Labels E L) from rfl,sum_insert (by simp [hj]),sum_singleton]
  rw [hs]
  norm_num only [Nat.cast_ofNat,show (2:ℝ)-1=1 from by norm_num,mul_one]
  rfl

theorem rowSum1157 (i : ↥d.positiveMass) (a : Fin p.A)
    (hu : p.current i = {(l,g,A), (l,g,B)}) :
    (∑ k, currentCharge d p a i k) = currentCharge d p a i l := by
  refine sum_eq_single_of_mem l (mem_univ _) ?_
  intro k _ hkl
  have hf : (p.current i).filter (fun z => z.1 = k) = ∅ := by
    rw [hu]
    simp [Ne.symm hkl]
  unfold currentCharge
  simp [hf]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.log1157
#print axioms Erdos366.Skeleton.Neutral.row1157
#print axioms Erdos366.Skeleton.Neutral.rowSum1157
