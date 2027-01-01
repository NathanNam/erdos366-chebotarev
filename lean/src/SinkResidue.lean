import SinkLimit

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000


variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]
  {x y : K} {M n j k cap : ℕ} {X : ℕ → ℝ} {B p U : ℝ}

theorem layer_count (hk : 0 < k) (hU : 1 ≤ U) (hc : (cap:ℝ) ≤ U*n) :
    (Fintype.card (Fin (cap/k+1)):ℝ) ≤ U*(1+(n:ℝ)/k) := by
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, mul_add, mul_one, ←mul_div_assoc]
  have hh : (↑(cap/k):ℝ) ≤ U*n/k := by
    apply (le_div_iff₀ (by exact_mod_cast hk)).mpr
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self cap k) hc
  exact (add_comm _ _).le.trans (add_le_add hU hh)

/-- A family of output rows may mix stations and schedules. The packet
data, its row identification, and the overall count still have to be supplied. -/
theorem into_residue {T : Slots K M} (h : NullPairs T) (D : ℕ → Inputs x y P S L n)
    (hx : Tendsto X atTop atTop) (hX : ∀ l, 192 ≤ X l)
    (h0 : ∀ l, (D l).mesh.z 0 = 1) (h1 : ∀ l, (D l).mesh.z (D l).mesh.N = X l)
    (A : S → Station K M) (R : S → Request K cap) (o : S → Station.Line k)
    (ha : ∀ a, (A a).T = T)
    (hd : ∀ l a, (A a).Supports (D l).mesh (X l))
    (heq : ∀ l a, (D l).scalar a = (A a).rows (R a) k (o a) (X l))
    (hB : 0 ≤ B)
    (hb : ∀ {I : Type} [Fintype I] (b : I → Bits K), grid.value (stack b) ≤ B * (Fintype.card I:ℝ)^2)
    (hn : 0 < n) (hk : 0 < k)
    (hcount : (Fintype.card S:ℝ) ≤ p * Module.finrank ℚ K * j * ((n:ℝ)+1) * k)
    (hU : 1 ≤ U) (hc : (cap:ℝ) ≤ U*n) :
    Under (fun l => residue (D l).build.data (Module.finrank ℚ K) (fieldDisc K))
      (residueRate (p*(B*U^2)) j k n) (cubic K n) := by
  refine residue_from_stacks h D hx hX h0 h1
    (fun a => (A a).layers (R a) k (o a)) (fun a => (A a).leaves (R a) k (o a))
    ?_ ?_ ?_ hB hb hn hk hcount (layer_count hk hU hc)
  · exact fun l a i => (hd l a).compact _ (((A a).layers (R a) k (o a) i).property.1)
  · intro l a i
    rw [← ha a]
    exact (A a).list_step (hd l a).waves _ _ i
  · intro l a
    rw [heq,← ha a]
    exact (A a).shape (R a) hk _ _

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms layer_count
#print axioms into_residue
