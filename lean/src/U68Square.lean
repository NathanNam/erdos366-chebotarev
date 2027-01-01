import U68Peel
import U68Transfer

namespace Erdos366.Jets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open Global366.Jet.L63 OAI.NumberTheory.Beal.Jets
variable {p : Nat.Primes} {F : Fontaine p} {S : Type} [CommRing S] {ι : F.A →+* S}
variable (A B : Place (F := F) ι)

/-- Sharp even in residue characteristic two when the mixed term
has enough extra divisibility. -/
theorem square_test {v : F.A} (hv : v ∈ F.T) (hv0 : v ≠ 0)
    (h2 : ‖(2:ℂ_[p])‖ ≤ ‖B.e A.ξ‖) :
    A.ξ^2 ∈ jet B (ι v) 2 ↔ ‖B.e A.ξ‖^2 ≤ ‖B.e (ι v)‖ := by
  obtain ⟨u,hu,d,he,he'⟩ := cut_lift B A.ξ
  have hx : A.ξ^2 = B.ξ * (B.ξ*d^2 + 2*d*ι u) + ι (u^2) := by
    rw [he,map_pow]
    ring
  rw [peel_iff B hv hv0 (F.T.pow_mem hu 2) hx 1,map_pow,norm_pow]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  have hr : ‖B.e (B.ξ*d^2 + 2*d*ι u)‖ ≤ ‖B.e (ι v)‖ := by
    rw [map_add,map_mul,at_zero,zero_mul,zero_add,map_mul,map_mul,map_ofNat,
        he',norm_mul,norm_mul]
    refine le_trans ?_ h
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (norm_nonneg _) (B.bound d)).trans h2) (norm_nonneg _)
  obtain ⟨c,hc,z,hz,_⟩ := cut_lift B (B.ξ*d^2 + 2*d*ι u)
  rw [peel_iff B hv hv0 hc hz 0]
  exact ⟨hr,Ideal.mem_span_pair.mpr ⟨0,z,by simp⟩⟩

open Global366 Global366.SymStep Global366.Jet
open Global366.Jet.L63 Global366.Jet.L62 OAI.NumberTheory.Beal.Jets NumberField
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {s t : ℤ} {g h : Fontaine.Branch p K}

variable {u v w : Tilt p} {j k : ℕ}

theorem square_sharp (hne : (s,g) ≠ (t,h)) (hu : u ≠ 0) (hv : v ≠ 0)
    (h2 : ‖(2:ℂ_[p])‖ ≤ ‖(actual t h).e (actual s g).ξ‖) :
    slotJet s g u 2 ≤ slotJet t h v 2 ↔
      nu p v ≤ min (nu p u) (2 * contact s g t h) := by
  rw [inclusion s g t h hu hv 2 (by decide),le_min_iff]
  apply and_congr_right'
  have he := compare_power hne hv 2
  rw [Nat.cast_ofNat] at he
  exact (square_test (actual s g) (actual t h) (bracket_mem p v) (bracket_ne_zero p hv) h2).trans he

end
end Erdos366.Jets
