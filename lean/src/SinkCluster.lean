import SinkSort
import ComponentOrbit

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {k t : ℕ}

namespace Station
variable {cap : ℕ} (A : Station K M) (R : Request K cap) {X : ℝ}

theorem station_for (T : Slots K M) (g : Aut K) :
    ∃ A : Station K M, A.T = T ∧ A.side g true := by
  let f : Fin M → Fin M := fun i => ⟨i.val*T.label g % M, Nat.mod_lt _ T.prime.pos⟩
  have cop : M.Coprime (T.label g) := T.prime.coprime_iff_not_dvd.mpr
    (fun h => (T.lt g).not_ge (Nat.le_of_dvd (T.pos g) h))
  have hf : Function.Injective f := by
    intro i j h
    have he : i.val*T.label g ≡ j.val*T.label g [MOD M] := congrArg Fin.val h
    apply Fin.ext
    have hu : i.val % M = j.val % M := Nat.ModEq.cancel_right_of_coprime cop he
    rwa [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at hu
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hf ⟨1,T.prime.one_lt⟩
  have hv : i.val*T.label g % M = 1 := congrArg Fin.val hi
  have hp : 0 < i.val := Nat.pos_of_ne_zero (fun e => by simp [e] at hv)
  exact ⟨⟨T,i.val,hp,i.isLt⟩,rfl,hv⟩

def w := A.T.root^A.a

theorem w_pow : A.w^M = 1 := by
  rw [w,←pow_mul,mul_comm,pow_mul,A.T.orderM.pow_eq_one,one_pow]

theorem tag_power (g : Aut K) : g A.w = A.T.root^(A.tag g) := by
  rw [w,map_pow,A.T.act,← pow_mul,mul_comm]
  let n := A.a * A.T.label g
  calc
    A.T.root ^ n = A.T.root^(n%M + M*(n/M)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,A.T.orderM.pow_eq_one,one_pow,mul_one]; rfl

theorem selected (g : Aut K) : cluster A.w A.T.root g ↔ ∃ b, A.side g b := by
  have hm := A.T.prime.one_lt
  have ht : A.tag g < M := Nat.mod_lt _ A.T.prime.pos
  have hp : A.T.root ^ (M-1) = (A.T.root)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,Nat.sub_add_cancel hm.le,A.T.orderM.pow_eq_one]
  rw [cluster,A.tag_power,← hp]
  constructor
  · rintro (h|h)
    · exact ⟨true,A.T.orderM.pow_inj ht hm (by simpa using h)⟩
    · exact ⟨false,A.T.orderM.pow_inj ht (show M-1 < M by omega) h⟩
  · rintro ⟨b,h⟩
    cases b <;> simp [side] at h <;> simp [h]

theorem scoped_loss [IsGalois ℚ K] (D : Mesh) (hk : 0 < k) (t : ℕ) (X : ℝ) :
    loss D (A.state R k t X) (A.fresh R k t X) =
      loss D (within A.w A.T.root (A.state R k t X))
        (within A.w A.T.root (A.fresh R k t X)) := by
  apply cluster_loss A.T.prime.pos A.w_pow
  intro g hg u
  have hh : ∀ i, ¬ A.hit i g u := fun i hi => hg ((A.selected g).mpr ⟨i.1,hi.1⟩)
  rw [state,Pi.add_apply,Pi.add_apply,core_off hh,add_zero]
  exact extn_mono (A:=A) (R.between hk (t+1)).1 X g u
end Station
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.station_for
#print axioms Station.w_pow
#print axioms Station.tag_power
#print axioms Station.selected
#print axioms Station.scoped_loss
