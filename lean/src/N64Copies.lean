import Y69Single

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {r s t : Type} [Fintype r] [Fintype s] [Fintype t]

abbrev V (r : Type) (X : ι → Type) (i : ι) := r → X i

def copies (r : Type) [Fintype r] (F : BProbe L I X) : BProbe L I (V r X) where
  raw := Probe.pi (fun _ : r => F.raw)
  floor := Probe.le_iff.mpr (fun W z hz =>
    World.has_tap.mpr ⟨hz.typed, World.at_pi.mpr (fun i =>
      (World.has_tap.mp ((World.has_pi.mp hz i).mono F.floor)).2)⟩)
  bd := by
    refine ⟨I.mass * ((Fintype.card r : ℝ) * F.cap),le_of_eq ?_⟩
    rw [Probe.len_pi, Finset.sum_const,Finset.card_univ,F.len_raw,
      ← map_nsmul, nsmul_eq_mul,mul_left_comm]

theorem copies_cap (F : BProbe L I X) :
    (copies r F).cap = (Fintype.card r : ℝ) * F.cap := by
  apply BProbe.scale_inj u I
  rw [BProbe.scale_cap, ← nsmul_eq_mul,map_nsmul,BProbe.scale_cap]
  exact (Probe.len_pi _).trans (by rw [Finset.sum_const,Finset.card_univ])

theorem copies_stable {F : BProbe L I X} (hf : F.Stable) :
    (copies r F).Stable := by
  intro c
  refine BProbe.le_iff.mpr fun W x hx => BProbe.has_pull.mpr ⟨hx.mono (copies r F).floor,?_⟩
  refine World.has_pi.mpr fun j => ?_
  exact (BProbe.has_pull.mp ((World.has_pi.mp hx j).mono
    (BProbe.raw_mono (hf (fun i => c i j))))).2

def diagonal (r : Type) (X : ι → Type) [∀ i, CommRing (X i)] (i : ι) :
    X i →+* V r X i := Pi.constRingHom r (X i)

theorem diag_le (F : BProbe L I X) :
    (copies r F).pull (fun i => (diagonal r X i).toAddMonoidHom) ≤ F := by
  refine BProbe.le_iff.mpr fun W x hx => BProbe.has_pull.mpr ⟨hx.mono F.floor,?_⟩
  exact World.has_pi.mpr fun _ => hx

def coeffs (r : Type) [Fintype r] : Coeff u (r → R) (V r X) where
  rep w i j := C.rep (w j) i
  one := C.one.mono fun _ hi => funext fun _ => hi
  add w z := (eventually_all.mpr fun j => C.add (w j) (z j)).mono fun _ h => funext h
  mul w z := (eventually_all.mpr fun j => C.mul (w j) (z j)).mono fun _ h => funext h

omit [∀ i, Finite (X i)] in
theorem compat (r : Type) [Fintype r] : Compatible (coeffs C r) C (diagonal r X) :=
  fun _ => Eventually.of_forall fun _ => rfl

def killed (Q : BProbe L I (V r X)) : Submodule R (r → R) :=
  columns _ _ _ (compat C r) Q

def column (w : r → R) : ∀ i, X i →+ V r X i :=
  col (coeffs C r) (diagonal r X) w

theorem killed_iff (Q : BProbe L I (V r X)) (w : r → R) :
    w ∈ killed C Q ↔ Q.pull (column C w) = ⊥ := by
  rw [killed,mem_columns,read_pull]
  rfl

theorem reverse_kill : Antitone (killed (L := L) (I := I) (r := r) C) :=
  col_anti _ _ _ (compat C r)

end
end Erdos366.Drop
