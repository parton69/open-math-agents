import OddValuation17.Certificate075

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk608 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P (P D (E D D)) D) D) D))) (E (P (P (P (P D (E (J 69 D) (E (J 69 D) D))) D) D) (E (J 75 D) (E (J 77 D) D))) (E (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 73 D) (E (J 75 D) D))) D) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) (E (J 93 D) (E (J 97 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D (E (J 81 D) D))) D) D) (E (J 87 D) (E (J 89 D) D))) (E (J 89 D) (E (J 91 D) D))) D) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 113 D) (E (J 117 D) D))) (E (J 121 D) (E (J 125 D) D))) D) D) (E (J 155 D) (E (J 165 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk608 : (State.search 2639 3360 47 3).Closed :=
  checkCertificate_sound cert_chunk608 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk609 : Certificate := (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) (E (J 93 D) D))) D) D) (E (J 99 D) (E (J 101 D) D))) D) (E (J 105 D) (E (J 107 D) D))) D) D) (E (J 119 D) (E (J 121 D) D))) (E (J 123 D) (E (J 127 D) D))) D) (E (J 137 D) (E (J 143 D) D))) D) D) (E (J 173 D) (E (J 181 D) D))) (E (J 191 D) (E (J 201 D) D))) D) D) (E (J 297 D) (E (J 333 D) D))) D) D) (E (J 1009 D) (E (J 1827 D) D))) D)) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) (E (J 133 D) D)) D) (E (J 149 D) D)) D) D) (E (J 191 D) D)) (E (J 215 D) D)) D) D) (E (J 361 D) D)) D) D) (E (J 2441 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk609 : (State.power 2639 3360 41 1 2).Closed :=
  checkCertificate_sound cert_chunk609 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk610 : Certificate := (P (P (P (P (S (State.search 2639 3360 47 3) chunk608) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) (E (J 91 D) D))) D) (E (J 95 D) (E (J 95 D) D))) D) D) (E (J 105 D) (E (J 107 D) D))) (E (J 109 D) (E (J 111 D) D))) D) (E (J 119 D) (E (J 123 D) D))) D) D) (E (J 145 D) (E (J 151 D) D))) (E (J 157 D) (E (J 165 D) D))) D) D) (E (J 223 D) (E (J 243 D) D))) D) D) (E (J 477 D) (E (J 603 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 157 D) D)) (E (J 171 D) D)) D) D) (E (J 253 D) D)) D) D) (E (J 637 D) D)) D) D))) (S (State.power 2639 3360 41 1 2) chunk609)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk610 : (State.search 2639 3360 39 3).Closed :=
  checkCertificate_sound cert_chunk610 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk611 : Certificate := (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 (P D (E D D))) D)) D) D) D) (E (J 119 D) (E (J 121 D) D))) D) D) (E (J 133 D) (E (J 135 D) D))) D) (E (J 145 D) (E (J 147 D) D))) D) D) (E (J 169 D) (E (J 175 D) D))) (E (J 181 D) (E (J 189 D) D))) D) (E (J 215 D) (E (J 225 D) D))) D) D) (E (J 311 D) (E (J 339 D) D))) (E (J 375 D) (E (J 419 D) D))) D) D) (E (J 1281 D) (E (J 2317 D) D))) D)) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 161 D) D)) D) D) (E (J 193 D) D)) (E (J 209 D) D)) D) (E (J 253 D) D)) D) D) (E (J 399 D) D)) (E (J 511 D) D)) D) D) (E (J 14327 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk611 : (State.power 2639 3360 37 1 2).Closed :=
  checkCertificate_sound cert_chunk611 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk612 : Certificate := (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 147 D) D)) D) (E (J 153 D) D)) D) D) D) D) D) D) (E (J 179 D) D)) D) (E (J 189 D) D)) (E (J 195 D) D)) D) (E (J 211 D) D)) (E (J 219 D) D)) D) (E (J 241 D) (E (J 247 D) D))) D) D) D) (E (J 311 D) (E (J 323 D) D))) D) D) (E (J 413 D) (E (J 439 D) D))) D) (E (J 551 D) (E (J 603 D) D))) D) D) (E (J 1271 D) (E (J 1661 D) D))) (E (J 2461 D) (E (J 4747 D) D))) D)) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 161 D) D)) (E (J 163 D) D)) D) D) (E (J 173 D) D)) D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 219 D) D)) D) (E (J 235 D) D)) (E (J 245 D) D)) D) (E (J 269 D) D)) (E (J 283 D) D)) D) (E (J 319 D) D)) D) D) D) (E (J 451 D) D)) D) D) (E (J 709 D) D)) D) (E (J 1239 D) D)) D) D)) (E (J 73 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk612 : (State.power 2639 3360 31 1 2).Closed :=
  checkCertificate_sound cert_chunk612 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk613 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 71 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 83 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) (E (J 191 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 119 D) D)) (E (J 125 D) D)) D) (E (J 139 D) D)) D) D) (E (J 173 D) D)) (E (J 191 D) D)) D) D) (E (J 301 D) D)) D) D) (E (J 1053 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk613 : (State.search 76531 97552 43 3).Closed :=
  checkCertificate_sound cert_chunk613 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk614 : Certificate := (P (P (P (S (State.search 76531 97552 43 3) chunk613) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) (E (J 163 D) D)) D) D) (E (J 215 D) D)) (E (J 245 D) D)) D) D) (E (J 453 D) D)) D) D)) D)) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) (E (J 211 D) D)) (E (J 231 D) D)) D) (E (J 285 D) D)) D) D) (E (J 485 D) D)) (E (J 659 D) D)) D) D)) (E (J 55 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk614 : (State.search 76531 97552 37 3).Closed :=
  checkCertificate_sound cert_chunk614 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk615 : Certificate := (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D (E (J 85 D) D))) D) (E (J 87 (P D (E D D))) (E (J 89 D) D))) D) D) (E (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) D))) (E (P (P (P (P (P (P D (E (J 87 D) (E (J 87 D) D))) D) (E (J 91 D) (E (J 93 D) D))) D) D) (E (J 101 D) (E (J 103 D) D))) (E (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) (E (J 95 D) D))) D) (E (J 99 D) (E (J 101 D) D))) D) D) (E (J 109 D) (E (J 113 D) D))) (E (J 115 D) (E (J 117 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk615 : (State.search 2093 2688 67 3).Closed :=
  checkCertificate_sound cert_chunk615 _ (by decide +kernel)

end OddValuation17
