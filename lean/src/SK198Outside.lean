import SK182Stage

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Flag Erdos366.HeadBlock Erdos366.BlockFlag
open Global366.Jet Global366.Jet.L62 OAI.NumberTheory.Beal.Jets
variable {m : ℕ} {ι : Type}

omit [NumberField E] [IsGalois ℚ E] in
theorem correct198 {p : Nat.Primes} (A : Mat m (𝓞 E)) (hA : IsUnit A)
    (c : ι → Fin m → (prism p).R E) (t : Fin m → Tilt p) :
    Erdos366.Layer.corrected (fun i j => ∑ l, c i l * (prism p).const E (A l j))
      (outside ((prism p).const E) A hA) t =
    Erdos366.Layer.corrected c (LinearEquiv.refl _ _) t := by
  let G := outside ((prism p).const E) A hA
  apply LinearMap.ext
  intro v
  let z := Erdos366.Layer.taps (fun j => Global366.Jet.L63.cutoff p ((prism p).R E) (t j)) v
  have h : (A.map ((prism p).const E)).mulVec (G z) = z := G.symm_apply_apply z
  funext i
  change ∑ j, (∑ l, c i l * (prism p).const E (A l j)) * G z j = ∑ j, c i j * z j
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg (c i l * ·) (congrFun h l)

variable {p : Nat.Primes} [Fintype ι]
    (τ : ι → Erdos366.Layer.Slot p E) (q : ι → ℕ)
    (A : Mat m (𝓞 E)) (hA : IsUnit A) (a c : ι → Fin m → E)
    (ha : Erdos366.Layer.Independent τ a) (hc : Erdos366.Layer.Independent τ c)
    (h : ∀ i j, a i j = ∑ l, c i l * (A l j : E))
include ha hc h

theorem volume198 (t : Fin m → Tilt p) (ht : ∀ j, t j ≠ 0) :
    Erdos366.Flag.volume τ q (outside ((prism p).const E) A hA) t a =
    Erdos366.Flag.volume τ q (LinearEquiv.refl _ _) t c := by
  choose w z hw hz using fun i => common_multiple (c i)
  let C : Clearing p c :=
    ⟨fun i => (w i:E), hw, fun i l => (prism p).const E (z i l),
      fun i l => ⟨1,z i l,by simp,by simpa using (hz i l).symm,by simp⟩⟩
  let B : Clearing p a :=
    ⟨C.scale,C.ne,fun i j => ∑ l, C.lift i l * (prism p).const E (A l j),by
      intro i j
      refine ⟨1,∑ l, z i l * A l j,by simp,?_,?_⟩
      · change (↑(1 : ℕ) : E) * ((w i : E) * a i j) = _
        rw [Nat.cast_one,one_mul,h,Finset.mul_sum]
        simp [hz,mul_assoc]
      · simp [C,map_sum,map_mul]⟩
  unfold Erdos366.Flag.volume
  rw [adjusted_eq τ q (outside ((prism p).const E) A hA) t ht a ha B (standard p a),
      adjusted_eq τ q (LinearEquiv.refl _ _) t ht c hc C (standard p c)]
  unfold adjusted
  rw [show Erdos366.Layer.corrected B.lift (outside ((prism p).const E) A hA) t =
    Erdos366.Layer.corrected C.lift (LinearEquiv.refl _ _) t from correct198 A hA C.lift t]

theorem outside198 (t : Fin m → ℝ) :
    signedCost τ q (outside ((prism p).const E) A hA) a t =
      signedCost τ q (LinearEquiv.refl _ _) c t := by
  obtain ⟨base,mono,_,_,translate⟩ := signed_laws τ q (outside ((prism p).const E) A hA) a ha
  exact congrFun (signed_unique τ q _ c hc _ (fun u hu =>
    (base u hu).trans (volume198 τ q A hA a c ha hc h u hu)) mono translate) t

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.correct198
#print axioms Erdos366.Skeleton.Neutral.volume198
#print axioms Erdos366.Skeleton.Neutral.outside198
