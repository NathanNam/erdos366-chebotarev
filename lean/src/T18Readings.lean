import T18Slot
import T18Coordinates

namespace Erdos366.Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

variable [IsGalois ℚ E] (τ : ι → Layer.Slot p E)
  (L M : Col ((prism p).R E) m →ₗ[(prism p).R E] (ι → (prism p).R E))
  (h : ∀ x i, M (step p E ∘ x) i = step p E (L x i))

include h in
theorem kernel_step (k : ι → ℕ) (x : Col ((prism p).R E) m) :
    requests (parameter (down τ)) M k (step p E ∘ x) = 0 ↔ requests (parameter τ) L k x = 0 := by
  rw [req_zero,req_zero]
  apply forall_congr'
  intro i
  rw [parameter_down,← map_pow,h]
  constructor
  · intro hd
    simpa only [RingEquiv.symm_apply_apply] using map_dvd (step p E).symm hd
  · exact map_dvd (step p E)

include h in
theorem readings_step (k : ι → ℕ) (i : ι) :
    readings (parameter (down τ)) (direction (down τ)) M k i =
    readings (parameter τ) (direction τ) L k i := by
  have same (x : Col ((prism p).R E) m) (z : (prism p).R E) :
      M (step p E ∘ x) i = parameter (down τ) i ^ k i * step p E z ↔
      L x i = parameter τ i ^ k i * z := by
    rw [h,parameter_down,← map_pow,← map_mul, (step p E).injective.eq_iff]
  ext y
  constructor
  · rintro ⟨x,z,hx,hz,hy⟩
    obtain ⟨v,rfl⟩ : ∃ v, step p E ∘ v = x :=
      ⟨(step p E).symm ∘ x, by ext j; simp⟩
    obtain ⟨t,rfl⟩ := (step p E).surjective z
    exact ⟨v,t,(kernel_step τ L M h k v).mp hx,(same v t).mp hz,hy.trans (direction_down τ i t)⟩
  · rintro ⟨x,z,hx,hz,hy⟩
    exact ⟨_,_,(kernel_step τ L M h k x).mpr hx,(same x z).mpr hz,
      hy.trans (direction_down τ i z).symm⟩

include h in
theorem colength_step [Fintype ι] [DecidableEq ι] (hp : Pivots τ L) (q : ι → ℕ) :
    colength (down τ) M q = (p.val:ℝ) * colength τ L q := by
  have ht : ∀ k i, PrincipalRead (parameter (down τ)) (direction (down τ)) M k i := by
    intro k i
    unfold PrincipalRead
    rw [readings_step τ L M h]
    exact hp.principal k i
  refine counts_induct (fun k => colength (down τ) M k = (p.val:ℝ) * colength τ L k) ?_ ?_ q
  · rw [colength,colength,measured _ _ _ _ (initial _ _),measured _ _ _ _ (initial _ _)]
    ring
  intro k i ih
  obtain ⟨z,hz,hr⟩ := hp.principal k i
  have hs : ∀ y, y ∈ readings (parameter (down τ)) (direction (down τ)) M k i ↔ z ∣ y := by
    rw [readings_step τ L M h]
    exact hr
  rw [increment _ _ ht k i z hz hs,hp.contribution _ _ _ hz hr,ih,discount_down]
  ring

end
end Erdos366.Transport
