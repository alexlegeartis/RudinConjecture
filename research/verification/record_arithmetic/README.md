# A diagnostic beyond the 01211 height cap

`Pilot01211NextOdd.lean` checks the modular certificate for the
literal index 71, all eight scales and both directions. The masks
allow at most six positions in 0 through 96, so the signed step
ratio at index 71 cannot yield nine square hits there.

This is outside the conditional production index cap 69 and does
not replace it. The result concerns the literal signed step ratio,
not proof that each rational point is in an abstract group orbit.
Replay with the built project's `StrongRudin.PilotModBridge` and
`StrongRudin.Pilot01211ScaledSieve` available on LEAN_PATH.

`Pilot01211OddSaturation.lean` filters the admissible signed classes
using the parity of the numerator at 2 and checks finite reduction
data for 3, 5, 7, 11, 13, 17 and 19. These data do not by themselves
prove that the point generates the rational group.
