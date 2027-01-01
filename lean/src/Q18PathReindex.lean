import Q18Defs

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer
variable {p : Nat.Primes} {E : Type} [Field E]
variable {J K : Type} {m : ℕ} (e : K ≃ J) (τ : J → Layer.Slot p E)

theorem independent_reindex (b : J → Fin m → E) (hb : Independent τ b) :
    Independent (τ ∘ e) (b ∘ e) := by
  intro i
  let f : {k // (τ ∘ e) k = (τ ∘ e) i} → {j // τ j = τ (e i)} :=
    fun k => ⟨e k.val,k.property⟩
  exact (hb (e i)).comp f fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))

variable [NumberField E] [IsGalois ℚ E] (q : J → ℕ) (F : Coordinates p E m) (u : Fin m → Tilt p)
    (a : J → Fin m → (prism p).R E)

/-- Reindexing preserves the whole set of pivot readings, before taking
the minimum. No assumption of independence is needed for this assertion. -/
theorem readings_reindex (i : K) :
    readings (parameter (τ ∘ e)) (direction (τ ∘ e)) (corrected (a ∘ e) F u) (q ∘ e) i =
      readings (parameter τ) (direction τ) (corrected a F u) q (e i) := by
  have hk (x : Col ((prism p).R E) m) :
      requests (parameter (τ ∘ e)) (corrected (a ∘ e) F u) (q ∘ e) x = 0 ↔
      requests (parameter τ) (corrected a F u) q x = 0 := by
    rw [req_zero,req_zero]
    constructor
    · intro h j
      obtain ⟨k,rfl⟩ := e.surjective j
      exact h k
    · exact fun h k => h (e k)
  ext y
  constructor
  · rintro ⟨x,z,h,hz,hy⟩
    exact ⟨x,z,(hk x).mp h,hz,hy⟩
  · rintro ⟨x,z,h,hz,hy⟩
    exact ⟨x,z,(hk x).mpr h,hz,hy⟩

variable [Fintype J] [Fintype K] [DecidableEq J]

/-- Reindex the actual shifted map and compare both colengths by following
matching requests. Only the original list needs a supplied pivot proof. -/
theorem colength_reindex (hp : Pivots τ (corrected a F u)) :
    colength (τ ∘ e) (corrected (a ∘ e) F u) (q ∘ e) = colength τ (corrected a F u) q := by
  classical
  let L := corrected a F u
  let M := corrected (a ∘ e) F u
  have hs (r : K → ℕ) (i : K) : PrincipalRead (parameter (τ ∘ e)) (direction (τ ∘ e)) M r i := by
    let k := r ∘ e.symm
    have he : k ∘ e = r := by ext j; simp [k]
    obtain ⟨z,hz,h⟩ := hp.principal k (e i)
    refine ⟨z,hz,?_⟩
    rw [← he,readings_reindex]
    exact h
  refine counts_induct (fun k =>
    colength (τ ∘ e) M (k ∘ e) = colength τ L k) ?_ ?_ q
  · change colength (τ ∘ e) M 0 = colength τ L 0
    rw [colength,colength,measured _ _ _ _ (initial _ _),measured _ _ _ _ (initial _ _)]
  intro k j ih
  obtain ⟨i,rfl⟩ := e.surjective j
  have he : bump k (e i) ∘ e = bump (k ∘ e) i := by
    ext t
    simp [bump]
  obtain ⟨z,hz,h⟩ := hp.principal k (e i)
  have hh : ∀ y, y ∈ readings (parameter (τ ∘ e)) (direction (τ ∘ e)) M (k ∘ e) i ↔ z ∣ y := by
    rw [readings_reindex]
    exact h
  rw [he,increment _ _ hs _ _ _ hz hh,hp.contribution _ _ _ hz h,ih]
  rfl

end
end Erdos366.Flag
