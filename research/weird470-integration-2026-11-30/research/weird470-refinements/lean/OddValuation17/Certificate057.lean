import OddValuation17.Certificate056

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk456 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2375 3120 137 3) chunk450) D) D) (E (J 137 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 311125 411840 161 2) chunk451) D) (E (J 1119 D) D)) D) D) (E (J 1559 D) D)) (E (J 1809 D) D)) D) D) D) D) (E (J 13619 D) D))) D)) D) (E (J 141 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 301625 399360 173 2) chunk452) D) D) (E (J 967 D) D)) D) (E (J 1127 D) D)) D) D) (E (J 1529 D) D)) D) D) (E (J 2483 D) D)) (E (J 3181 D) D)) D) D) D)) D)) D) D) D) D) D) D) (E (J 165 (P (P (P (P (P (P (P (P (P (P (S (State.search 268375 355680 187 2) chunk453) D) D) (E (J 1899 D) D)) (E (J 2151 D) D)) D) D) (E (J 3673 D) D)) D) D) (E (J 15215 D) D))) D)) D) (E (J 173 (P (P (P (P (P (P (P (P (S (State.search 258875 343200 191 2) chunk454) D) D) D) D) (E (J 4893 D) D)) (E (J 6993 D) D)) D) D)) D)) (E (J 179 (P (P (P (P (P (P (S (State.search 254125 336960 193 2) chunk455) (E (J 3103 D) D)) D) D) D) D) (E (J 29013 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk456 : (State.search 2375 3120 107 3).Closed :=
  checkCertificate_sound cert_chunk456 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk457 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 501 D) D)) (E (J 505 D) D)) D) (E (J 517 D) D)) D) D) D) D) D) D) (E (J 563 D) D)) D) D) D) D) (E (J 603 D) D)) (E (J 613 D) D)) D) (E (J 633 D) D)) D) D) (E (J 665 D) D)) (E (J 677 D) D)) D) D) (E (J 719 D) D)) D) D) (E (J 769 D) D)) D) D) (E (J 827 D) D)) D) D) D) D) (E (J 957 D) D)) (E (J 991 D) D)) D) D) (E (J 1109 D) D)) D) (E (J 1209 D) D)) (E (J 1267 D) D)) D) (E (J 1407 D) D)) D) D) D) D) D) (E (J 2191 D) D)) D) D) D) D) D) (E (J 5811 D) D)) (E (J 8243 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk457 : (State.search 244625 324480 197 2).Closed :=
  checkCertificate_sound cert_chunk457 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk458 : Certificate := (J 199 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 541 D) D)) D) (E (J 553 D) D)) (E (J 561 D) D)) D) (E (J 573 D) D)) D) D) D) D) D) D) (E (J 629 D) D)) D) D) D) D) (E (J 681 D) D)) (E (J 693 D) D)) D) (E (J 719 D) D)) D) D) (E (J 763 D) D)) (E (J 779 D) D)) D) D) (E (J 833 D) D)) D) D) (E (J 899 D) D)) D) D) (E (J 981 D) D)) D) D) D) D) (E (J 1171 D) D)) (E (J 1221 D) D)) D) D) (E (J 1405 D) D)) D) (E (J 1569 D) D)) (E (J 1671 D) D)) D) (E (J 1923 D) D)) D) D) D) D) D) (E (J 3757 D) D)) D) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk458 : (State.search 239875 318240 103 2).Closed :=
  checkCertificate_sound cert_chunk458 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk459 : Certificate := (P (P (P (P (P (S (State.search 2375 3120 107 3) chunk456) D) (E (J 191 (P (P (S (State.search 244625 324480 197 2) chunk457) D) (E (J 60115 D) D))) D)) (E (S (State.search 239875 318240 103 2) chunk458) D)) D) (E (J 217 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 693 D) D)) D) (E (J 713 D) D)) (E (J 725 D) D)) D) (E (J 747 D) D)) D) D) D) D) D) D) (E (J 845 D) D)) D) D) D) D) (E (J 941 D) D)) (E (J 963 D) D)) D) (E (J 1013 D) D)) D) D) (E (J 1103 D) D)) (E (J 1137 D) D)) D) D) (E (J 1257 D) D)) D) D) (E (J 1415 D) D)) D) D) (E (J 1629 D) D)) D) D) D) D) (E (J 2225 D) D)) (E (J 2411 D) D)) D) D) (E (J 3253 D) D)) D) (E (J 4297 D) D)) (E (J 5143 D) D)) D) (E (J 8639 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk459 : (State.search 2375 3120 97 3).Closed :=
  checkCertificate_sound cert_chunk459 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk460 : Certificate := (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2375 3120 97 3) chunk459) D) D) D) (E (J 271 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 1909 D) D)) D) (E (J 2069 D) D)) (E (J 2159 D) D)) D) (E (J 2373 D) D)) D) D) D) D) D) D) (E (J 3759 D) D)) D) D) D) D) (E (J 6855 D) D)) (E (J 8277 D) D)) D) (E (J 14365 D) D)) D) D)) D)) D) D) (E (J 347 D) D)) D) (E (J 439 D) D)) D) D) (E (J 805 D) (E (J 945 D) D))) (E (J 1161 D) (E (J 1503 D) D))) D) (E (J 31815 D) D))) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 323 D) D)) (E (J 341 D) D)) D) (E (J 389 D) D)) (E (J 421 D) D)) D) (E (J 509 D) D)) D) D) D) (E (J 955 D) D)) D) D) (E (J 4127 D) D))) (E (J 81 D) (E (J 81 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk460 : (State.power 125 156 19 1 3).Closed :=
  checkCertificate_sound cert_chunk460 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk461 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 1503 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D D) D) D) (E (J 1791 D) D)) (E (J 1911 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 2069 D) D)) (E (J 2229 D) D)) D) D) (E (J 2929 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 2247 D) D)) (E (J 2437 D) D)) D) D) (E (J 3299 D) D)) D) (E (J 4377 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1883 D) D)) D) D) D) D) (E (J 2729 D) D)) (E (J 3013 D) D)) D) D) (E (J 4455 D) D)) D) (E (J 6675 D) D)) (E (J 8967 D) D)) D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk461 : (State.search 2125 2808 219 3).Closed :=
  checkCertificate_sound cert_chunk461 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk462 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2125 2808 219 3) chunk461) D) D) D) (E (J 233 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 2703 D) D)) D) D) (E (J 3609 D) D)) D) D) D) D) (E (J 8891 D) D)) (E (J 12839 D) D)) D) D)) D)) D) D) D) D) D) (E (J 251 (P (P (P (P (P D D) D) (E (J 11715 D) D)) D) D)) D)) (E (J 253 (P (P (P (P (P D (E (J 8129 D) D)) D) D) (E (J 28905 D) D)) D)) D)) D) (E (J 261 (P D (E (J 54479 D) D))) D)) (E (J 265 D) D)) D) D) D) D) (E (J 287 D) D)) (E (J 291 D) D)) D) D) (E (J 309 D) D)) D) D) (E (J 331 D) D)) D) (E (J 347 D) D)) D) D) (E (J 379 D) D)) D) D) (E (J 419 D) D)) (E (J 435 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk462 : (State.search 2125 2808 149 3).Closed :=
  checkCertificate_sound cert_chunk462 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk463 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) (E (J 77 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 93 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) (E (J 119 D) D)) D) D) (E (J 145 D) D)) (E (J 157 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 139 D) D)) (E (J 145 D) D)) D) (E (J 167 D) D)) D) D) (E (J 219 D) D)) (E (J 249 D) D)) D) D) (E (J 471 D) D)) D) D) (E (P D D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk463 : (State.search 26875 34364 47 3).Closed :=
  checkCertificate_sound cert_chunk463 _ (by decide +kernel)

end OddValuation17
