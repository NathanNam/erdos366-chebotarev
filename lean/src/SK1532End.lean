import SK1532Raw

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


open Erdos366.CollisionGate Erdos366.BatchGate Erdos366.RingGate
open Erdos366.AgreeGate

omit [IsGalois ℚ E] in
theorem rawPrefix1532 {H p r m : ℕ} [Fact p.Prime] (s : Finset (FinPlace E))
    (hb : 0 < batch G) (hr : r ≤ batch G) (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ)
    (hH : 0 < H) (cover : Covers s H) (over : AboveAll s p) (split : Split E p)
    (hm : m ∣ H) :
    let A := actual s hb δ h
    let n := Erdos366.BatchGate.lengths s H p (batch G) r
    let Q := Batch (localData A) n
    let q := fun x => reduction A n (vector (batch G) δ x)
    ∃ f : Q →+ (Fin (batch G) → ModO E m), Function.Surjective f ∧
      ∀ x b, f (q x) b = modO m (x b) := by
  intro A n Q q
  let u : (Fin (batch G) → 𝓞 E) →+ Q := {
    toFun := q
    map_zero' := by
      change reduction A n (vector (batch G) δ 0) = 0
      have hz : vector (batch G) δ 0 = 0 := by simp [vector]
      rw [hz]
      exact map_zero _
    map_add' := by
      intro a c
      have hv : vector (batch G) δ (a + c) =
          vector (batch G) δ a + vector (batch G) δ c := by
        simp only [vector,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
      change reduction A n (vector (batch G) δ (a + c)) =
        reduction A n (vector (batch G) δ a) + reduction A n (vector (batch G) δ c)
      rw [hv]
      exact map_add _ _ _
  }
  have hu : Function.Surjective u :=
    (actual_onto s hb δ h n).comp (vector_onto hb δ)
  let w : (Fin (batch G) → 𝓞 E) →+ (Fin (batch G) → ModO E m) :=
    AddMonoidHom.pi fun i => (modO m).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : Fin (batch G) => 𝓞 E) i)
  have hk : u.ker ≤ w.ker := by
    intro a ha
    have eq : u a = u 0 := (AddMonoidHom.mem_ker.mp ha).trans (map_zero u).symm
    have rect := rawEq1532 s hb hr δ h hH cover over split a 0 eq
    have low := observe_low hr rect
    apply AddMonoidHom.mem_ker.mpr
    funext i
    change modO m (a i) = 0
    apply modO_eq_zero.mpr
    have ha' : (H : 𝓞 E) ∣ a i - 0 :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrFun low i))
    rw [sub_zero] at ha'
    exact dvd_trans (Nat.cast_dvd_cast (α := 𝓞 E) hm) ha'
  let f := u.liftOfSurjective hu ⟨w,hk⟩
  have apply_f (a : Fin (batch G) → 𝓞 E) : f (q a) = w a :=
    AddMonoidHom.liftOfRightInverse_comp_apply ..
  refine ⟨f,?_,fun a i => congrFun (apply_f a) i⟩
  intro z
  choose a ha using fun i => modO_surjective (z i)
  exact ⟨q a,(apply_f a).trans (funext ha)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rawPrefix1532
