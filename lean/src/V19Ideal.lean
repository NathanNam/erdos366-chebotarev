import V19Reduce
import V19TargetCut

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer

variable {S ι : Type} [CommRing S]

theorem modulo_pair (a z r v : S) (ha : a ∈ pair z r) :
    v ∈ pair z r ↔ Ideal.Quotient.mk (pair a z) r ∣ Ideal.Quotient.mk (pair a z) v := by
  let π := Ideal.Quotient.mk (pair a z)
  have hz : z ∈ pair a z := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  constructor
  · intro h
    obtain ⟨b,c,rfl⟩ := Ideal.mem_span_pair.mp h
    exact ⟨π c,by simp only [π,map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hz,
      zero_mul,zero_add,mul_comm]⟩
  · rintro ⟨u,hu⟩
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective u
    have he : v - r*c ∈ pair a z := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,map_mul,hu,sub_self])
    have hl : pair a z ≤ pair z r := by
      apply Ideal.span_le.mpr
      rintro _ (rfl|h)
      · exact ha
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact Ideal.subset_span (Set.mem_insert _ _)
    have hc : r*c ∈ pair z r :=
      Ideal.mem_span_pair.mpr ⟨0,c,by rw [zero_mul,zero_add,mul_comm]⟩
    simpa only [sub_add_cancel] using (pair z r).add_mem (hl he) hc

theorem reduce_pair (z : S) (ξ : ι → S) (q : ι → ℕ) (v : ι → S) :
    (LinearMap.range (z • (LinearMap.id : Target ξ q →ₗ[S] Target ξ q))).mkQ
      (reduceAt ξ q v) = 0 ↔ ∀ i, v i ∈ pair z (ξ i ^ q i) := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,cutAll_kernel,LinearMap.mem_ker]
  exact ⟨fun h i => (Submodule.Quotient.mk_eq_zero _).mp (congrFun h i),
    fun h => funext fun i => (Submodule.Quotient.mk_eq_zero _).mpr (h i)⟩

end
end Erdos366.FiniteImage
