import OddHighExponent.Certificate024

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk200 : Certificate := (P (P (P (P (P (S (State.search 3125 3906 41 4) chunk199) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 145 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 139 D) D)) D) (E (J 157 D) D)) D) D) (E (J 205 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 177 D) D)) (E (J 189 D) D)) D) (E (J 225 D) D)) D) D) (E (J 335 D) D)) (E (J 411 D) D)) D) D) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P D D) (E (J 305 D) D)) (E (J 345 D) D)) D) (E (J 483 D) D)) D) D) (E (J 1611 D) D)) (E (J 13559 D) D))) D)) D) (E (J 65 (P (P (P (P (P (P (P D (E (J 423 D) D)) D) D) (E (J 747 D) D)) (E (J 1043 D) D)) D) (E (J 7711 D) D))) D)) (E (J 71 (P (P (P (P D (E (J 795 D) D)) D) D) (E (J 4327 D) D))) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 247 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 335 D) D)) (E (J 383 D) D)) D) (E (J 561 D) D)) D) D) D)) (E (J 61 (P (P (P (P (P (P (P D D) (E (J 409 D) D)) (E (J 485 D) D)) D) (E (J 811 D) D)) D) D)) D)) D) D) (E (J 69 (P (P (P (P D D) D) (E (J 1797 D) D)) (E (J 5699 D) D))) D)) D) D) (E (J 83 D) D)) D) (E (J 99 D) D)) (E (J 113 D) D)) D) (E (J 161 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk200 : (State.search 3125 3906 31 4).Closed :=
  checkCertificate_sound cert_chunk200 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk201 : Certificate := (E (J 13 (P (P (P (P (P (P (P (P (S (State.search 3125 3906 31 4) chunk200) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 439 D) D)) (E (J 525 D) D)) D) D)) D) D) (E (J 67 (P (P (P (P D D) (E (J 1197 D) D)) (E (J 2201 D) D)) D)) D)) (E (J 71 (P (P (P D D) D) (E (J 3469 D) D))) D)) D) D) (E (J 81 D) D)) D) D) (E (J 103 D) D)) D) (E (J 129 D) D)) (E (J 149 D) D)) D) (E (J 247 D) D)) D) D)) D)) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 1009 D) D)) D)) (E (J 47 D) D))) D) (E (J 73 (P (P D D) D)) (E (J 93 D) D))) (E (J 133 D) (E (J 237 D) D))) D)) (E (J 13 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 65 D) D)) (E (J 71 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 101 D) D)) (E (J 113 D) D)) D) (E (J 161 D) D)) D) D) D)) (E (J 31 (P (P (P (P (P (P (P D D) (E (J 129 D) D)) (E (J 151 D) D)) D) (E (J 249 D) D)) D) D)) D)) D) D) (E (J 43 (P (P (P D D) (E (J 1065 D) D)) D)) D)) D) (E (J 73 D) (E (J 93 D) D))) (E (J 133 D) (E (J 241 D) D))) D)) (E (J 13 (P (P (P (P (P (P (P D D) D) (E (J 43 D) D)) D) (E (J 73 D) D)) (E (J 133 D) D)) D)) (E (J 13 (P (P (P D (E (J 73 D) D)) (E (J 133 D) D)) D)) (E (J 13 D) (E (J 13 D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk201 : (State.power 1 1 5 5 4).Closed :=
  checkCertificate_sound cert_chunk201 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk202 : Certificate := (E (J 13 (P (P (P (P (P (P (P (S (State.search 125 156 29 4) chunk180) D) D) (S (State.power 125 156 23 1 3) chunk185)) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2375 3120 107 3) chunk188) D) (E (J 191 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 2191 D) D)) D) D) D) D) D) (E (J 5811 D) D)) (E (J 8243 D) D)) D) (E (J 60133 D) D))) D)) (E (J 199 (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 3757 D) D)) D) D) D) D) D)) D)) D) (E (J 217 (P (P D D) D)) D)) D) D) D) (E (J 271 D) D)) D) D) (E (J 347 D) D)) D) (E (J 439 D) D)) D) D) (E (J 805 D) D)) (E (J 1161 D) D)) D) (E (J 31821 D) D))) (E (J 81 (P D (E (J 4127 D) D))) (E (J 81 D) D)))) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 287 D) D)) (E (J 291 D) D)) D) D) (E (J 309 D) D)) D) D) (E (J 331 D) D)) D) (E (J 347 D) D)) D) D) (E (J 379 D) D)) D) D) (E (J 419 D) D)) (E (J 435 D) D)) D) D) D) D) (E (J 551 D) D)) (E (J 583 D) D)) D) D) (E (J 725 D) D)) D) (E (J 877 D) D)) D) D) D) D) D) D) (E (J 5855 D) D)) D)) (E (J 173 D) (E (J 179 D) (E (J 179 D) D))))) D)) (E (J 13 (P (P (S (State.search 625 781 19 4) chunk198) (E (J 129 D) (E (J 223 D) (E (J 235 D) D)))) D)) (S (State.power 1 1 5 5 4) chunk201)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk202 : (State.power 1 1 5 3 4).Closed :=
  checkCertificate_sound cert_chunk202 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk203 : Certificate := (E (J 7 (P (P (S (State.search 5 6 13 4) chunk108) (E (J 53 (P (P (S (State.search 55 72 59 3) chunk122) D) D)) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 605 798 137 3) chunk128) D) D) (E (J 311 (P (P (P D (E (J 20951 D) D)) D) (E (J 132611 D) D))) D)) D) (E (J 337 D) D)) D) D) D) D) D) D) (E (J 501 D) D)) D) (E (J 597 D) D)) (E (J 665 D) D)) D) (E (J 875 D) D)) (E (J 1051 D) D)) D) (E (J 1831 D) D)) D) D)) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 349 D) D)) D) D) (E (J 397 D) D)) D) (E (J 437 D) D)) D) D) D) D) D) D) (E (J 763 D) D)) D) (E (J 1013 D) D)) (E (J 1223 D) D)) D) (E (J 2187 D) D)) (E (J 3753 D) D)) D)) (E (J 97 D) (E (J 97 D) (E (J 97 D) D))))))) D)) (E (J 13 (P (P (S (State.search 25 31 19 4) chunk161) (E (J 63 (P (P (P (P (P (P (P (P (P (S (State.search 425 558 83 3) chunk169) D) (E (J 351 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 2169 D) D)) (E (J 2223 D) D)) D) D) D) D) (E (J 2553 D) D)) D) D) D) (E (J 2917 D) D)) D) (E (J 3147 D) D)) D) D) D) (E (J 3757 D) D)) D) D) (E (J 4425 D) D)) D) (E (J 5039 D) D)) D) D) (E (J 6405 D) D)) D) D) (E (J 8895 D) D)) D) D) D) (E (J 19283 D) D)) D) D) (E (J 215369 D) D))) (E (J 373 D) D))) D) D) (E (J 553 D) (E (J 615 D) D))) (E (J 699 D) (E (J 811 D) D))) D) (E (J 1673 D) (E (J 2645 D) D))) D)) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 219 D) D)) D) (E (J 231 D) D)) D) D) D) D) D) D) (E (J 297 D) D)) D) (E (J 329 D) D)) (E (J 349 D) D)) D) (E (J 401 D) D)) (E (J 433 D) D)) D) (E (J 527 D) D)) D) D) D) (E (J 1023 D) D)) D) D) (E (J 5765 D) D))) (E (J 83 D) (E (J 83 D) D))))) D)) (S (State.power 1 1 5 3 4) chunk202)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk203 : (State.power 1 1 5 1 4).Closed :=
  checkCertificate_sound cert_chunk203 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk204 : Certificate := (E (P (P (P D (E D (E (P D D) (E (P D D) D)))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E D (E (J 33 D) D))) (E (J 35 D) (E (J 35 D) (E (J 35 D) D)))) D) D) (E (P (P (P (P D (E (J 33 D) (E (J 35 D) D))) (E (J 37 D) (E (J 39 D) D))) D) D) (E (P (P (P (P D (E (J 35 D) D)) (E (J 37 D) D)) D) D) D)))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 35 D) (E (J 37 D) D))) (E (J 37 D) (E (J 39 D) D))) D) D) (E (P (P (P (P (P D D) (E (J 37 D) D)) (E (J 41 D) D)) D) D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D (E (J 35 D) D)) (E (J 39 D) D)) D) D) D)) D) D)))) (E (P (P (P D (E (P D D) (E (P D D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 35 D) (E (J 37 D) D))) (E (J 39 D) (E (J 41 D) D))) D) D) (E (P (P (P (P (P D D) (E (J 39 D) D)) (E (J 41 D) D)) D) D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 39 D) D)) (E (J 43 D) D)) D) D) D)) D) D))) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 37 D) D)) (E (J 39 D) D)) D) D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk204 : (State.power 13 14 17 1 4).Closed :=
  checkCertificate_sound cert_chunk204 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk205 : Certificate := (E (P (P (P (P (P (P D (E D (E (P D D) D))) (E (P (P D D) (E (J 37 D) (E (J 39 D) D))) (E (P (P D D) (E (J 39 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 43 D) (E (J 45 D) D))) D) D) (E (J 55 D) (E (J 59 D) D))) (E (J 63 D) (E (J 67 D) (E (J 69 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 47 D) D)) D) D) (E (J 61 D) (E (J 65 D) D))) (E (J 71 D) (E (J 77 D) D))) D) D) (E (P (P (P (P (P (P (P D (E (J 47 D) D)) D) D) (E (J 61 D) D)) (E (J 71 D) D)) D) D) D)))) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 41 D) (E (J 43 D) D))) (E (P (P D D) (E (J 43 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 49 D) D)) D) D) (E (J 65 D) (E (J 69 D) D))) (E (J 75 D) (E (J 83 D) D))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) D) (E (J 73 D) D)) (E (J 87 D) D)) D) D) D))) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 41 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 49 D) D)) D) D) (E (J 65 D) D)) (E (J 77 D) D)) D) D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk205 : (State.power 187 216 19 1 3).Closed :=
  checkCertificate_sound cert_chunk205 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk206 : Certificate := (E (P (P (P (P D D) (E (P (P (P D (E D (E (P D (E D D)) D))) D) D) (E (P (P (P D (E (P D (E (J 33 D) D)) D)) D) D) D))) D) (E (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P (P D D) D) (E (J 43 D) (E (J 45 D) D))) (E (P (P (P D D) D) (E (J 45 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 45 D) D)) D) (E (J 51 D) D)) D) D) (E (J 67 D) (E (J 73 D) D))) (E (J 79 D) (E (J 87 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) D) D) (E (J 77 D) D)) (E (J 93 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 39 D) D)) D) D) (E (J 47 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 47 D) D)) (E (J 51 D) D)) D) (E (J 57 D) D)) D) D) (E (J 83 D) D)) (E (J 101 D) D)) D) D) D)) D) D))) (E (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 43 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 45 D) D)) D) (E (J 51 D) D)) D) D) (E (J 69 D) D)) (E (J 81 D) D)) D) D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk206 : (State.power 11 12 17 2 4).Closed :=
  checkCertificate_sound cert_chunk206 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk207 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) (E (P (P D (E D D)) D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 49 D) (E (J 49 D) D))) (E (J 51 D) (E (J 53 D) D))) D) (E (J 59 D) (E (J 61 D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 63 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P D (E (J 49 D) (E (J 49 D) D))) D) (E (J 53 D) (E (J 55 D) D))) (E (J 57 D) (E (J 59 D) D))) D) (E (J 67 D) (E (J 71 D) D))) D) D) (E (J 103 D) (E (J 115 D) (E (J 117 D) D)))) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) D) (E (J 57 D) D)) (E (J 61 D) D)) D) (E (J 73 D) D)) D) D) (E (J 117 D) (E (J 133 D) D))) (E (P D (E (J 119 D) D)) D)))) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) (E (J 63 D) D))) D) D) (E (J 71 D) (E (J 73 D) D))) D) D) (E (J 85 D) (E (J 89 D) D))) D) (E (J 103 D) (E (J 109 D) D))) (E (J 115 D) (E (J 123 (P D D)) D))) D) (E (J 165 D) (E (J 187 D) D))) D) D) (E (J 1039 D) D))) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 71 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) (E (J 125 D) D)) (E (J 147 D) D)) D) (E (J 235 D) D)) D) D)) (E (J 31 (P (P (P (P (P D (E (J 149 D) D)) D) (E (J 241 D) D)) D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk207 : (State.search 2717 3360 23 3).Closed :=
  checkCertificate_sound cert_chunk207 _ (by decide +kernel)

end OddHighExponent
