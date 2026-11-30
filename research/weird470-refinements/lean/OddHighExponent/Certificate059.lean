import OddHighExponent.Certificate058

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk472 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D (E (J 43 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 61 D) D)) (E (J 65 D) D)) D) (E (J 77 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 53 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 65 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) (E (J 77 D) D)) (E (J 85 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 71 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) (E (J 127 D) D)) (E (J 149 D) D)) D) (E (J 241 D) D)) D) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 71 D) D)) D) D) (E (J 81 D) D)) (E (J 83 D) D)) D) D) (E (J 99 D) D)) D) D) (E (J 131 D) D)) D) (E (J 175 D) D)) (E (J 219 D) D)) D) (E (J 501 D) D)) D)) D)) D) D) (E (P (P (P D (E (J 35 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk472 : (State.search 4199 5040 23 4).Closed :=
  checkCertificate_sound cert_chunk472 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk473 : Certificate := (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P D (E (P D D) D)) D) (E (P D D) D))) (E (P D (E (P (P D (E (P D D) D)) D) D)) D))) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E D D)) (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) (E (P D D) D))) D) (E (P (P D (E (P D D) D)) D) D))) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 45 D) D)) D) D) D)) D)) D) D) (E (P D D) D))) D) (E (P (S (State.search 4199 5040 23 4) chunk472) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 33 D) D)) (E (J 37 D) D)) D) D) D)) D) D))) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 35 D) D)) (E (J 37 D) D)) D) D) D)) D) D)) D))) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P D D) (E (P (P D D) D) D)) D) D)) (E (P (P (P (P D D) (E (P (P (P D (E (P D (E (P D D) D)) D)) D) D) D)) D) (E (P (P (P (P (P D (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 37 (P D D)) D)) (E (J 41 D) D)) D) D) D)) D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk473 : (State.search 1 1 13 7).Closed :=
  checkCertificate_sound cert_chunk473 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk474 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 61 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 65 D) D)) D) (E (J 75 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) (E (J 77 D) D)) D) (E (J 91 D) D)) (E (J 103 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 89 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 93 D) D)) D) (E (J 115 D) D)) (E (J 131 D) D)) D) D)) D) D) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) D) (E (J 127 D) D)) D) D) (E (J 181 D) D)) D) (E (J 279 D) D)) (E (J 405 D) D)) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk474 : (State.search 3553 4320 29 4).Closed :=
  checkCertificate_sound cert_chunk474 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk475 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 71 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 71 (P D (E D D))) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 125 D) D)) D) D) (E (J 177 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D) (E (J 145 D) D)) D) D) (E (J 221 D) D)) D) (E (J 389 D) D)) D)) D) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 121 D) D)) D) D) (E (J 149 D) D)) (E (J 161 D) D)) D) D) (E (J 233 D) D)) D) D) (E (J 515 D) D)) D) (E (J 621083 D) D))) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 131 D) D)) D) D) D) (E (J 147 D) D)) D) D) (E (J 169 D) D)) D) (E (J 187 D) D)) D) D) (E (J 231 D) D)) (E (J 255 D) D)) D) (E (J 323 D) D)) D) D) (E (J 605 D) D)) (E (J 905 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk475 : (State.search 81719 103680 31 3).Closed :=
  checkCertificate_sound cert_chunk475 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk476 : Certificate := (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D (E (P D (E (J 45 D) D)) D)) D) (E (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 49 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 81 D) D)) (E (J 89 D) D)) D) (E (J 115 D) D)) D) D) D)) D)) D) D) (E (P D D) D))) D) (E (P (P (P (P (S (State.search 3553 4320 29 4) chunk474) D) D) (E (P (P (P (S (State.search 81719 103680 31 3) chunk475) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 169 D) D)) D) (E (J 181 D) D)) D) D) D) (E (J 217 D) D)) D) D) (E (J 263 D) D)) D) (E (J 315 D) D)) D) D) (E (J 465 D) D)) (E (J 563 D) D)) D) (E (J 1061 D) D)) D) D)) (E (J 67 D) D))) D) D) (E (P (P (P (P D (E (J 61 D) D)) (E (J 71 D) D)) D) D) D))) D) (E (P (P (P (P (P D (E (P D (E (J 41 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 63 D) D)) (E (J 75 D) D)) D) D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk476 : (State.search 187 216 19 5).Closed :=
  checkCertificate_sound cert_chunk476 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk477 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P D (E (P D D) D)) D) D)) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E (J 57 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 81 D) D)) D) (E (J 97 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 69 D) D)) D) D) (E (J 79 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 79 D) D)) D) D) (E (J 95 D) D)) D) D) (E (J 121 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 141 D) D)) D) (E (J 193 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D) (E (J 145 D) D)) D) D) (E (J 221 D) D)) D) (E (J 385 D) D)) (E (J 671 D) D)) D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk477 : (State.search 3289 4032 31 4).Closed :=
  checkCertificate_sound cert_chunk477 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk478 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 65 D) D)) (E (J 67 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (J 97 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 165 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 201 D) D)) D) (E (J 331 D) D)) D)) D) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 419 D) D)) D) (E (J 2253 D) D))) D)) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) (E (J 211 D) D)) (E (J 229 D) D)) D) (E (J 283 D) D)) D) D) (E (J 477 D) D)) (E (J 647 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk478 : (State.search 95381 120960 31 3).Closed :=
  checkCertificate_sound cert_chunk478 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk479 : Certificate := (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 69 D) D)) D) D) (E (J 79 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 139 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 63 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) (E (J 113 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D) (E (J 145 D) D)) D) D) (E (J 219 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 289 D) D)) D) (E (J 659 D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk479 : (State.search 2717 3360 37 4).Closed :=
  checkCertificate_sound cert_chunk479 _ (by decide +kernel)

end OddHighExponent
