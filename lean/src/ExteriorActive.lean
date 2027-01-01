import ExteriorJoint

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open GainLink.Packet GainLink NumberField Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {D : Mesh}
  {l m k cap : ℕ} {X : ℝ}

variable {A : Station K M} {g d : Aut K} {i : Port}

theorem core_end (hD : A.Supports D X) (hl : l < D.N) (h : A.hit i g (D.z l)) :
    D.z (l+1) ≤ 192 := by
  by_contra! hh
  let q := fun (_ : Port) (_ : Aut K) => (1:ℕ)
  have ht := hD.compact _ (Station.core_step A q)
  have hs : D.z l < 192 := h.2.2.trans_le (A.pulse i).upper
  have he := ht.on_cell g l hl 192 ⟨hs.le,hh⟩
  rw [Station.core_on h,Station.core_off (A:=A) (g:=g) (u:=192)
    (fun j hj => (hj.2.2.trans_le (A.pulse j).upper).false)] at he
  exact Nat.zero_ne_one he

variable [IsGalois ℚ K]

def Related (g d : Aut K) := d = g ∨ edge g d

theorem Related.flip (he : Related g d) : Related d g := by
  rcases he with rfl|⟨φ,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨φ,partner_involutive φ g⟩

theorem relevant (hd : Related g d) {u : ℝ} (h : A.hit i g u) :
    cluster A.w A.T.root d := by
  have hg := (A.selected g).mpr ⟨i.1,h.1⟩
  rcases hd with rfl|⟨φ,rfl⟩
  · exact hg
  · exact (cluster_partner A.T.prime.pos A.w_pow φ g _).mpr hg

omit [IsGalois ℚ K] in
theorem changes_flip (a b : Prof K) :
    changeAt D g d a b l m = changeAt D d g a b m l := by
  unfold changeAt pairLoss
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exterior
#print axioms core_end
#print axioms relevant
