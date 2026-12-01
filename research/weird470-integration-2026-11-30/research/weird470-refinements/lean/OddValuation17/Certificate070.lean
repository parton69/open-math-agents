import OddValuation17.Certificate069

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk560 : Certificate := (P (P (P (P (P (P D (E (P D D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P D (E D (E (J 55 D) D))) D) D) (E (J 61 D) (E (J 63 D) D))) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) D))) (E (P (P (P (P (P (P D (E (J 57 D) (E (J 57 D) D))) D) D) (E (J 65 D) (E (J 67 D) D))) D) (E (J 75 D) (E (J 79 D) D))) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 67 D) (E (J 69 D) D))) D) D) (E (J 79 D) (E (J 81 D) D))) D) (E (J 93 D) (E (J 99 D) D))) (E (J 105 D) (E (J 111 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) (E (J 101 D) D)) (E (J 113 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk560 : (State.search 3059 3840 37 3).Closed :=
  checkCertificate_sound cert_chunk560 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk561 : Certificate := (P (P (P (S (State.search 3059 3840 37 3) chunk560) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) (E (J 73 D) D))) D) D) (E (J 81 D) (E (J 83 D) D))) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 101 D) (E (J 105 D) D))) D) D) (E (J 133 D) (E (J 141 D) D))) D) (E (J 179 D) (E (J 199 D) D))) (E (J 225 D) (E (J 257 D) D))) D) (E (J 531 D) (E (J 855 D) (E (J 869 D) D)))) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) (E (J 113 D) D)) D) D) (E (J 153 D) D)) D) (E (J 219 D) D)) (E (J 289 D) D)) D) (E (J 1145 D) (E (J 6161 D) D)))) (E (J 35 (P (P (P D (E (J 293 D) D)) D) (E (J 1189 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk561 : (State.search 3059 3840 31 3).Closed :=
  checkCertificate_sound cert_chunk561 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk562 : Certificate := (P (S (State.search 3059 3840 31 3) chunk561) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) (E (J 79 D) D))) (E (J 81 D) (E (J 81 D) D))) D) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 99 D) (E (J 101 D) D))) (E (J 103 D) (E (J 107 D) D))) D) D) (E (J 129 D) (E (J 135 D) D))) D) D) (E (J 187 D) (E (J 203 D) D))) D) (E (J 293 D) (E (J 347 D) D))) (E (J 435 D) (E (J 581 D) D))) D)) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) D) (E (J 153 D) D)) D) D) (E (J 237 D) D)) D) (E (J 443 D) D)) (E (J 869 D) D))) (E (J 39 (P (P (P D D) (E (J 451 D) D)) (E (J 901 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk562 : (State.search 3059 3840 29 3).Closed :=
  checkCertificate_sound cert_chunk562 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk563 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 87 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 67 D) D)) D) D) (E (J 75 D) D)) D) D) (E (J 93 D) D)) D) (E (J 113 D) D)) (E (J 129 D) D)) D) (E (P (P D (E (J 143 D) D)) D) D))) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 101 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 175 D) D)) D) (E (J 267 D) D)) (E (J 379 D) (E (J 485 D) D))) D) (E (J 14109 D) D))) (E (J 37 (P (P (P (P (P D (E (J 213 D) D)) D) (E (J 365 D) D)) (E (J 611 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk563 : (State.search 70357 88480 31 3).Closed :=
  checkCertificate_sound cert_chunk563 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk564 : Certificate := (E (P (P (P (S (State.search 70357 88480 31 3) chunk563) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 129 D) D)) D) D) (E (J 169 D) D)) D) D) (E (J 283 D) D)) D) (E (J 625 D) (E (J 935 D) D))) (E (J 2045 D) D))) (E (J 41 (P (P (P (P D D) (E (J 419 D) D)) D) (E (J 2231 D) D))) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 75 D) D)) D) (E (J 87 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 93 D) D)) D) (E (J 113 D) D)) (E (J 131 D) D)) D) D)) D) D) (E (J 37 (P (P (P (P (P (P (P D D) D) (E (J 177 D) D)) D) (E (J 271 D) D)) (E (J 389 D) D)) D)) D)) (E (J 39 (P (P (P (P (P (P (P D (E (J 171 D) D)) D) D) (E (J 289 D) D)) D) (E (J 659 D) D)) (E (J 2437 D) D))) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk564 : (State.power 133 160 23 2 3).Closed :=
  checkCertificate_sound cert_chunk564 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk565 : Certificate := (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 51 D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (P (P D (E (J 67 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) (E (J 85 D) D)) (E (J 95 D) (E (J 101 D) D))) D) (E (J 125 D) (E (J 139 D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 93 D) D)) (E (J 105 D) D)) D) (E (J 145 D) D)) D) D) D))) (E (P (P (P (P (P (P D (E (P D (E (J 55 D) D)) D)) D) (E (P (P (P D (E (J 63 D) D)) (E (J 69 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) (E (J 95 D) D)) (E (J 107 D) D)) D) (E (J 147 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk565 : (State.power 2527 3048 29 1 3).Closed :=
  checkCertificate_sound cert_chunk565 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk566 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 55 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) (E (J 79 D) D)) D) (E (J 93 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 69 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) (E (J 125 D) D)) (E (J 145 D) (E (J 157 D) D))) D) (E (P (P (P D (E (J 137 D) D)) (E (J 161 D) D)) D) D))) D) D) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 205 D) D)) D) (E (J 341 D) (E (J 415 D) D))) (E (J 547 D) (E (J 805 D) D))) D)) (E (J 39 (P (P (P (P (P D D) (E (J 259 D) D)) D) (E (J 519 D) D)) (E (J 1225 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk566 : (State.search 58121 73152 31 3).Closed :=
  checkCertificate_sound cert_chunk566 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk567 : Certificate := (E (P (P (P (S (State.search 58121 73152 31 3) chunk566) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) (E (J 143 D) D)) D) D) (E (J 197 D) D)) D) D) (E (J 367 D) D)) D) (E (J 1283 D) (E (J 3997 D) D)))) (E (J 43 (P (P (P (P D D) D) (E (J 639 D) D)) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 85 D) D)) D) D)) (E (P (P (P (P D D) (E (J 93 D) D)) D) (E (J 113 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 161 D) D)) (E (J 195 D) D)) D) D)) D) D) (E (J 39 (P (P (P (P (P (P (P (P D D) (E (J 185 D) D)) D) D) (E (J 327 D) D)) D) (E (J 891 D) D)) (E (J 74343 D) D))) D)) (E (J 45 (P (P (P (P (P (P D D) D) (E (J 305 D) D)) D) D) (E (J 1105 D) D))) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk567 : (State.power 2527 3048 23 1 3).Closed :=
  checkCertificate_sound cert_chunk567 _ (by decide +kernel)

end OddValuation17
