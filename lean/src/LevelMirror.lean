import LevelStage

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

variable (T : Slots K M) {g d : Aut K} (u v : Freq)

theorem mirror_axis [IsGalois ℚ K] (φ : K →+* ℂ) (g : Aut K) :
    axis T (partner φ g) = axis T g ∧ partner φ g ≠ g := by
  let A := place T g
  have hu : cluster A.w A.T.root g := (A.selected g).mpr ⟨true,center T g⟩
  have hp := (cluster_partner A.T.prime.pos A.w_pow φ g _).mpr hu
  exact ⟨Subtype.ext ((in_cluster T _ _).mp ((A.selected _).mp hp)),
    fun h => T.distinct φ g (congrArg T.label h)⟩

namespace Change
variable (D : Change n) (i : Fin (n+1)) (hc : 2*n ≤ Z)

theorem on_neighbor (hne : d ≠ g) (ha : axis T d = axis T g) (b : Bool) :
    (place T g).requested (D.ask i hc g b) d v.val =
      if D.need i then D.guardAt (traceSpec v) else 0 := by
  by_cases hw : ∃ a, (place T g).hit a d v.val
  · exact D.off_class i hc T g b hne v hw.choose_spec
  · push Not at hw
    have hk := (in_cluster T d g).mpr (congrArg Subtype.val ha)
    rw [requested,core_off hw,missed (u:=v) hk hw]
    simp [guardAt,Spec.bottom,Spec.ceiling,Spec.base,Interlace.quiet]

def drift (p q : Spec) : ℝ :=
  ((D.after.row p i:ℝ) - D.before.row p i) * D.guardAt q

def data (h : Aut K) (b : Bool) (a : Aut K) (w : Freq) : ℝ :=
  (place T h).requested (D.ask i hc h b) a w.val

theorem owner_change (hne : d ≠ g) (ha : axis T d = axis T g) :
    D.data T i hc g true g u * D.data T i hc g true d v -
    D.data T i hc g false g u * D.data T i hc g false d v =
      D.drift i (traceSpec u) (traceSpec v) := by
  unfold data
  rw [D.own i hc T g true u,D.own i hc T g false u,
    D.on_neighbor T v i hc hne ha true,D.on_neighbor T v i hc hne ha false]
  by_cases hh : D.need i
  · simp only [hh,ite_true,line,endAt,Bool.false_eq_true,ite_false,drift,sub_mul]
  · have he : D.before.row (traceSpec u) i = D.after.row (traceSpec u) i :=
      Classical.byContradiction fun hn => hh ⟨u,hn⟩
    simp [hh,drift,he]

theorem pair_change (hne : d ≠ g) (ha : axis T d = axis T g) (h : Aut K) :
    D.data T i hc h true g u * D.data T i hc h true d v -
    D.data T i hc h false g u * D.data T i hc h false d v =
      (if h = g then D.drift i (traceSpec u) (traceSpec v) else 0) +
      (if h = d then D.drift i (traceSpec v) (traceSpec u) else 0) := by
  by_cases hg : h = g
  · subst h
    rw [ite_eq_left rfl,ite_eq_right (Ne.symm hne),add_zero]
    exact D.owner_change T u v i hc hne ha
  rw [ite_eq_right hg,zero_add]
  by_cases hd : h = d
  · subst h
    rw [ite_eq_left rfl,mul_comm,mul_comm (D.data T i hc d false g u)]
    exact D.owner_change T v u i hc (Ne.symm hne) ha.symm
  rw [ite_eq_right hd]
  unfold data
  rw [D.away i hc T h (Ne.symm hg) u,D.away i hc T h (Ne.symm hd) v,sub_self]
end Change

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms mirror_axis
#print axioms Change.on_neighbor
#print axioms Change.owner_change
#print axioms Change.pair_change
