import IsolateNormScale

namespace Global366.SlotEnergy.Component.Splice.Cross.Masked
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K : Type} [Field K] [NumberField K] {x y c d : K}
open Net

/-- The graded part of Plan with a variable order list on the
symmetric block. The standard Plan fixes it even outside the cluster. -/
def Rows (A : System K n) (p : Samples K → Spec) (x y c d : K)
    (B : Coord n A.S → Coord n A.S → K) : Prop :=
  ∀ (g : Aut K) (u : Freq),
    (∀ k, LinearIndependent K (atLevel (A.incoming p (g,u)) B k)) ∧
    Adapted (priorities n A.r) B (A.incoming p (g,u))
      (monomials A.S n x y c d g).row (A.outgoing (goal p n) (g,u))

/-- A sequence of common matrices for the masked input and output.
The prices and all normalized limiting minors use the same readout. -/
def Realized (A : System K n) (p : Samples K → Spec) (x y c d : K)
    (Y : (K →ₐ[ℚ] ℂ) → Matrix (Coord n A.S) (Coord n A.S) ℂ) : Prop :=
  x*d-y*c = 1 ∧ Function.Injective A.r ∧
  ∃ F : ℕ → Coord n A.S → Coord n A.S → K,
    (∀ l, Rows A p x y c d (F l)) ∧
    (∀ (τ : K →ₐ[ℚ] ℂ) i j, Tendsto (fun l => τ (F l i j)) atTop (𝓝 (Y τ i j))) ∧
    A.UnitCuts x y c d p label (goal p n) Y

theorem realize {A : System K n} {p : Samples K → Spec} (hd : x*d-y*c=1) (σ : K →+* ℂ)
    (h : A.Valid p label x y c d (goal p n)) {r : InfinitePlace K → A.S → ℝ}
    (hb : Balances A x y p label (goal p n) r) :
    Realized A p x y c d (limitRows A r) := by
  let B := startRows A
  have hv : B.Valid p label x y c d (goal p n) := start_valid h
  have hr := priced_with (Real.log hexScale) (A:=B) hv (r:=r) hb
  obtain ⟨s,t,hs,ht,ha⟩ := approximate (Real.log hexScale) B r
  refine ⟨hd,h.1,fun l i => s l i • (rightMatrix B (t l)).row i,?_,ha,hr⟩
  intro l g u
  have hv' := valid_scaled hd hv σ (t l) (ht l) g u
  exact ⟨fun k => left_free _ (hs l) (hv'.1 k),left_adapted _ (hs l) hv'.2⟩

theorem realized_owners (p : Samples K → Spec) {c' d' : K} (hd : x*d-y*c=1) (hd' : x*d'-y*c'=1)
    (σ : K →+* ℂ) (d₀ : Listing (Aut K)) (hj : 0 < J) (he : Even n) :
    let B := matrix n p label x y c d (schedule d₀ n J J)
    ∃ r : InfinitePlace K → B.S → ℝ,
      Owned B x y c d r ∧ Realized B p x y c' d' (limitRows B r) := by
  obtain ⟨r,hb,ho⟩ := full_owned x y c d p label d₀ hj he
  refine ⟨r,ho,realize hd' σ ?_ hb⟩
  apply reread hd hd' (all_events hd p label d₀ hj he)
  exact (complete p label d₀ hj he).monotone (fun _ _ _ _ => le_rfl)

end
end Global366.SlotEnergy.Component.Splice.Cross.Masked
open Global366.SlotEnergy.Component.Splice.Cross.Masked
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.realize
#print axioms Global366.SlotEnergy.Component.Splice.Cross.Masked.realized_owners
