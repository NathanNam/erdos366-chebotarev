import ExteriorControl
import ReflectNormalize

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

variable (A : Station K M)
open Reflection

theorem tag_card {a : ℕ} (ha : a ∈ Ico 1 M) :
    (univ.filter fun g => A.tag g = a).card = (fixes A.T).card := by
  obtain ⟨σ,hσ⟩ := A.T.onto A.a A.pos A.lt
  have ht (g : Aut K) : A.T.label (σ*g) = A.tag g := by
    have he := A.T.product σ g
    rw [hσ] at he
    exact (he.trans (Nat.mod_modEq _ _).symm).eq_of_lt_of_lt (A.T.lt _) (Nat.mod_lt _ A.T.prime.pos)
  have hs := Equiv.sum_comp (Equiv.mulLeft σ)
    (fun g => if A.T.label g = a then (1:ℕ) else 0)
  simp only [(show ∀ g : Aut K, Equiv.mulLeft σ g = σ*g from fun _ => rfl),ht,←sum_filter,sum_const,smul_eq_mul,mul_one] at hs
  exact hs.trans (fiber_card A.T ha)

theorem population_eq :
    population A = 2 * (fixes A.T).card := by
  have hm := A.T.large
  let L := univ.filter (fun g => A.tag g = 1)
  let R := univ.filter (fun g => A.tag g = M-1)
  have he : univ.filter (fun g => cluster A.w A.T.root g) = L ∪ R := by
    ext g
    simp [A.selected,L,R,Station.side,Bool.exists_bool,or_comm]
  have hdis : Disjoint L R := by
    apply disjoint_left.mpr
    intro g h1 h2
    have a := (mem_filter.mp h1).2
    have b := (mem_filter.mp h2).2
    omega
  rw [population,he,card_union_of_disjoint hdis]
  unfold L R
  rw [tag_card A (a:=1) (mem_Ico.mpr ⟨le_rfl,by omega⟩),
    tag_card A (a:=M-1) (mem_Ico.mpr ⟨by omega,by omega⟩),two_mul]

theorem rate_degree [IsGalois ℚ K] (cap : ℕ) :
    rate A cap = 1536 * Module.finrank ℚ K * bound cap / ((M:ℝ)-1)^2 := by
  have hm : (1:ℝ) < M := by exact_mod_cast A.T.prime.one_lt
  rw [rate,population_eq,degree_count A.T,Nat.cast_mul,Nat.cast_ofNat]
  have hh : (M:ℝ)-1 ≠ 0 := (sub_pos.mpr hm).ne'
  field_simp
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms population_eq
#print axioms rate_degree
