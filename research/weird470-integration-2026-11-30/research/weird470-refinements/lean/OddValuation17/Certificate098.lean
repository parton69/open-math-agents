import OddValuation17.Certificate097

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk784 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 19481 25536 109 3) chunk783) (E (J 127 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 885 D) D)) (E (J 961 D) D)) D) D) D) D) (E (J 1781 D) D)) (E (J 2187 D) D)) D) D) (E (J 7967 D) D)) D)) D)) D) (E (J 135 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 1299 D) D)) (E (J 1467 D) D)) D) D) D) D) (E (J 4947 D) D)) (E (J 10223 D) D))) D)) (E (J 137 (P (P (P (P (P (P (P (P (P D D) D) (E (J 1725 D) D)) (E (J 2035 D) D)) D) D) D) D) (E (J 85435 D) D))) D)) D) (E (J 147 (P (P (P (P (P D (E (J 2343 D) D)) D) D) (E (J 5703 D) D)) (E (J 11493 D) D))) D)) D) D) D) (E (J 169 D) D)) D) D) (E (J 197 D) D)) D) (E (J 223 D) D)) D) D) (E (J 291 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk784 : (State.search 19481 25536 73 3).Closed :=
  checkCertificate_sound cert_chunk784 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk785 : Certificate := (P (P (P (P (P (P (S (State.search 847 1064 31 4) chunk777) (E (J 37 (P (P (P (P (P (P (P (P (P (P (S (State.search 24563 31920 59 3) chunk782) D) D) (E (J 141 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 701 D) D)) D) D) (E (J 809 D) D)) D) D) (E (J 973 D) D)) D) (E (J 1133 D) D)) D) D) (E (J 1539 D) D)) D) D) (E (J 2513 D) D)) (E (J 3231 D) D)) D) D) D)) D)) D) D) (E (J 215 D) (E (J 237 D) D))) D) (E (J 369 D) (E (J 459 D) D))) (E (J 627 D) (E (J 987 D) D))) D)) (E (J 39 (P (P (P (P (P (P (P D (E (J 169 D) D)) D) D) (E (J 285 D) D)) D) (E (J 643 D) D)) (E (J 2249 D) D))) D))) D) D) (E (J 57 (P (P (P (P (P (P (P (S (State.search 19481 25536 73 3) chunk784) (E (J 327 D) D)) D) (E (J 449 D) D)) D) D) (E (J 1293 D) D)) (E (J 4435 D) D))) (E (J 65 D) (E (J 65 D) D)))) D) (E (J 119 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 883 D) D)) (E (J 973 D) D)) D) D) (E (J 1439 D) D)) D) (E (J 2193 D) D)) D) D) D)) (E (J 175 D) (E (J 179 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk785 : (State.search 847 1064 19 4).Closed :=
  checkCertificate_sound cert_chunk785 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk786 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P D (E (J 139 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 209 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 229 D) D)) D) D) (E (J 343 D) D)) (E (J 423 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 233 D) D)) D) D) (E (J 351 D) D)) D)) D) D) (E (J 57 (P (P (P (P (P (P D D) (E (J 415 D) D)) D) D) (E (J 1035 D) D)) (E (J 2381 D) D))) D)) D) D) (E (J 65 (P (P (P (P D (E (J 793 D) D)) (E (J 1137 D) D)) D) (E (J 19685 D) D))) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 267 D) D)) D) D) D)) (E (P (P (P (P D (E (J 313 D) D)) D) D) (E (J 573 D) D)) D)) D) D) (E (J 61 (P (P (P (P (P D (E (J 469 D) D)) D) (E (J 767 D) D)) D) D)) D)) D) D) (E (J 71 (P D (E (J 6569 D) D))) D)) D) (E (J 83 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk786 : (State.search 9317 11712 41 4).Closed :=
  checkCertificate_sound cert_chunk786 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk787 : Certificate := (P (P (P (P (P (P (S (State.search 9317 11712 41 4) chunk786) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 857 D) D)) D) D) D)) (E (J 63 (P (P (P (P D (E (J 691 D) D)) D) (E (J 1617 D) D)) D)) D)) D) D) (E (J 73 D) D)) D) D) (E (J 87 D) D)) D) (E (J 107 D) D)) (E (J 121 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 163 D) D)) D) (E (J 239 D) D)) (E (J 325 D) D)) D) (E (J 2031 D) D))) D)) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 121 D) D)) D) D) (E (J 157 D) D)) D) D) (E (J 251 D) D)) D) (E (J 495 D) D)) (E (J 1097 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk787 : (State.search 9317 11712 29 4).Closed :=
  checkCertificate_sound cert_chunk787 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk788 : Certificate := (E (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 55 D) D)) D) (E (P (P D (E (J 57 D) D)) D) D))) (E (P (P (P (P (P D D) D) (E (J 59 D) (E (J 59 D) D))) D) (E (J 65 D) (E (J 69 D) D))) (E (P (P (P (P D D) (E (J 61 D) D)) D) (E (J 69 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) (E (J 71 D) D))) D) (E (J 79 D) (E (J 83 D) D))) (E (J 87 D) (E (J 93 D) D))) D) (E (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 73 D) D)) D) (E (J 85 D) D)) (E (J 93 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 57 (P D (E D D))) D)) D) D)) (E (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 63 D) D)) D) (E (J 71 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 87 D) D)) (E (J 95 D) D)) D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk788 : (State.power 1127 1368 31 1 3).Closed :=
  checkCertificate_sound cert_chunk788 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk789 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) (E (J 63 D) D))) D) (E (P (P (P D D) (E (J 65 D) D)) D) D))) (E (P (P (P (P (P (P (P D D) (E (J 57 D) D)) D) D) (E (J 67 D) (E (J 69 D) D))) D) (E (J 77 D) (E (J 81 D) D))) (E (P (P (P (P D D) (E (J 69 D) D)) D) (E (J 81 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) (E (J 85 D) D))) D) (E (J 97 D) (E (J 101 D) D))) (E (J 107 D) (E (J 115 D) D))) D) (E (P (P (P (P (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 87 D) D)) D) (E (J 103 D) D)) (E (J 117 D) D)) D) D))) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 139 D) (E (J 147 D) D))) D) (E (J 189 D) (E (J 211 D) D))) (E (J 241 D) (E (J 281 D) D))) D) (E (J 635 D) (E (J 1159 D) D))) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 117 D) D)) D) D) (E (J 161 D) D)) D) (E (J 235 D) D)) (E (J 319 D) D)) D) (E (J 1769 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk789 : (State.search 32683 41040 31 3).Closed :=
  checkCertificate_sound cert_chunk789 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk790 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E D (E (P D D) D))) (E (P (P D D) (E (J 49 D) (E (J 51 D) D))) (E (P (P D D) (E (J 51 D) D)) D))) D) (E (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 51 D) D)) D)) D) D))) D) D) (S (State.power 1127 1368 31 1 3) chunk788)) (E (S (State.search 32683 41040 31 3) chunk789) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 61 D) D)) D) D) (E (J 73 D) D)) D) (E (J 85 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 109 D) D)) (E (J 123 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 165 D) D)) D) (E (J 243 D) D)) (E (J 333 D) D)) D) (E (J 2357 D) D))) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk790 : (State.search 1127 1368 29 4).Closed :=
  checkCertificate_sound cert_chunk790 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk791 : Certificate := (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P (P D (E D D)) D) D) (E (J 61 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 65 D) D)) D) (E (J 75 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 67 D) D)) D) D) (E (J 79 D) D)) D) (E (J 93 D) D)) (E (J 105 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) (E (J 77 D) D)) D) (E (J 89 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 95 D) D)) D) (E (J 117 D) D)) (E (J 135 D) D)) D) D)) D) D) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 103 D) D)) D) D) (E (J 129 D) D)) D) D) (E (J 185 D) D)) D) (E (J 291 D) D)) (E (J 427 D) D)) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk791 : (State.search 25921 31521 29 4).Closed :=
  checkCertificate_sound cert_chunk791 _ (by decide +kernel)

end OddValuation17
