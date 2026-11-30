import OddValuation17.Certificate005

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk48 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 467 D) D)) (E (J 471 D) D)) D) (E (J 483 D) D)) D) D) (E (J 503 D) D)) (E (J 509 D) D)) D) D) (E (J 533 D) D)) D) D) (E (J 559 D) D)) D) D) (E (J 589 D) D)) D) D) D) D) (E (J 653 D) D)) (E (J 669 D) D)) D) D) (E (J 719 D) D)) D) (E (J 761 D) D)) (E (J 783 D) D)) D) (E (J 835 D) D)) D) D) D) D) D) (E (J 1061 D) D)) D) D) D) D) D) (E (J 1519 D) D)) (E (J 1645 D) D)) D) (E (J 1989 D) D)) (E (J 2227 D) D)) D) D) D) D) (E (J 6209 D) D)) (E (J 10035 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk48 : (State.search 305767 405384 177 2).Closed :=
  checkCertificate_sound cert_chunk48 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk49 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 831 D) D)) (E (J 833 D) D)) D) D) D) D) D) (E (J 847 D) D)) D) D) D) D) (E (J 859 D) D)) D) D) D) D) D) D) (E (J 877 D) D)) D) (E (J 881 D) D)) D) D) D) (E (J 891 D) D)) D) (E (J 897 D) D)) D) D) (E (J 907 D) D)) D) D) D) (E (J 919 D) D)) D) (E (J 925 D) D)) D) D) (E (J 933 D) D)) D) D) (E (J 943 D) D)) D) D) D) (E (J 957 D) D)) D) D) D) D) (E (J 975 D) D)) D) D) D) (E (J 991 D) D)) D) D) D) D) (E (J 1013 D) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk49 : (State.search 14399 19152 685 2).Closed :=
  checkCertificate_sound cert_chunk49 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk50 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 14399 19152 685 2) chunk49) (E (J 1029 D) D)) D) D) (E (J 1043 D) D)) D) (E (J 1053 D) D)) D) D) D) D) D) (E (J 1085 D) D)) (E (J 1089 D) D)) D) D) (E (J 1107 D) D)) D) D) (E (J 1123 D) D)) D) (E (J 1137 D) D)) (E (J 1143 D) D)) D) D) D) D) (E (J 1175 D) D)) D) D) D) D) D) (E (J 1219 D) D)) (E (J 1227 D) D)) D) (E (J 1243 D) D)) D) D) (E (J 1269 D) D)) D) D) (E (J 1297 D) D)) (E (J 1305 D) D)) D) D) (E (J 1335 D) D)) D) D) (E (J 1367 D) D)) D) D) D) D) (E (J 1423 D) D)) D) D) (E (J 1461 D) D)) (E (J 1475 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk50 : (State.search 14399 19152 569 2).Closed :=
  checkCertificate_sound cert_chunk50 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk51 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 14399 19152 569 2) chunk50) D) D) (E (J 1517 D) D)) D) D) (E (J 1563 D) D)) D) D) D) D) (E (J 1647 D) D)) D) D) (E (J 1703 D) D)) D) D) D) D) D) D) D) D) (E (J 1909 D) D)) (E (J 1937 D) D)) D) D) D) D) D) (E (J 2123 D) D)) D) D) (E (J 2233 D) D)) D) (E (J 2315 D) D)) D) D) D) (E (J 2505 D) D)) D) (E (J 2615 D) D)) D) D) D) (E (J 2871 D) D)) D) D) D) D) D) (E (J 3393 D) D)) D) (E (J 3621 D) D)) (E (J 3747 D) D)) D) (E (J 4033 D) D)) D) D) D) (E (J 4785 D) D)) D) D) (E (J 5589 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk51 : (State.search 14399 19152 443 2).Closed :=
  checkCertificate_sound cert_chunk51 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk52 : Certificate := (P (P (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P (P D D) (E (J 57 D) (E (J 59 D) D))) D) D) (E (J 67 D) (E (J 69 D) D))) D) (E (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) D))) (E (P (P (P (P (P (P (P D D) (E (J 61 D) (E (J 63 D) D))) D) D) (E (J 73 D) (E (J 75 D) D))) D) (E (J 85 D) (E (J 89 D) D))) (E (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (J 75 D) D)) D) (E (J 89 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) (E (J 63 D) D))) (E (J 65 D) (E (J 65 D) D))) D) D) (E (J 73 D) (E (J 75 D) D))) D) D) (E (J 89 D) (E (J 93 D) D))) D) (E (J 107 D) (E (J 115 D) D))) (E (J 123 D) (E (J 131 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 95 D) D)) D) (E (J 117 D) D)) (E (J 135 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk52 : (State.search 9317 11712 37 3).Closed :=
  checkCertificate_sound cert_chunk52 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk53 : Certificate := (P (P (P (P (S (State.search 9317 11712 37 3) chunk52) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) (E (J 81 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 117 D) (E (J 123 D) D))) D) D) (E (J 163 D) (E (J 177 D) D))) D) (E (J 239 D) (E (J 275 D) D))) (E (J 327 D) (E (J 403 D) D))) D) (E (J 2033 D) D))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 101 D) D)) (E (J 107 D) D)) D) D) (E (J 133 D) D)) D) D) (E (J 195 D) D)) D) (E (J 315 D) D)) (E (J 487 D) D)) D)) D))) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 91 D) (E (J 91 D) D))) D) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 113 D) (E (J 117 D) D))) (E (J 121 D) (E (J 125 D) D))) D) D) (E (J 157 D) (E (J 167 D) D))) D) D) (E (J 253 D) (E (J 285 D) D))) D) (E (J 495 D) (E (J 671 D) D))) (E (J 1099 D) (E (J 3037 D) D)))) (E (J 41 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) (E (J 131 D) D)) (E (J 141 D) D)) D) D) (E (J 193 D) D)) D) D) (E (J 355 D) D)) D) (E (J 1151 D) D))) (E (J 41 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk53 : (State.search 9317 11712 29 3).Closed :=
  checkCertificate_sound cert_chunk53 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk54 : Certificate := (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 193 D) D)) D) D) (E (J 229 D) D)) D) (E (J 265 D) D)) D) D) (E (J 363 D) (E (J 391 D) D))) (E (J 423 D) (E (J 461 D) D))) D) (E (J 651 D) (E (J 761 D) D))) D) D) (E (J 11277 D) D))) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 175 D) D)) D) (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 233 D) D)) D) D) D) (E (J 297 D) D)) D) D) (E (J 389 D) D)) D) (E (J 509 D) D)) D) D) (E (J 1071 D) D)) (E (J 1807 D) D)) D)) (E (J 67 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk54 : (State.power 9317 11712 23 1 2).Closed :=
  checkCertificate_sound cert_chunk54 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk55 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 267 D) D)) D) D) (E (J 275 D) D)) D) D) D) D) (E (J 287 D) D)) (E (J 291 D) D)) D) D) (E (J 299 D) D)) D) (E (J 307 D) D)) (E (J 311 D) D)) D) (E (J 317 D) D)) D) D) D) D) D) (E (J 345 D) D)) D) D) D) D) D) (E (J 383 D) D)) (E (J 391 D) D)) D) (E (J 409 D) D)) (E (J 417 D) D)) D) D) D) D) (E (J 475 D) D)) (E (J 489 D) D)) D) D) (E (J 539 D) D)) D) D) (E (J 607 D) D)) D) (E (J 667 D) D)) D) D) (E (J 789 D) D)) D) D) (E (J 985 D) D)) (E (J 1079 D) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk55 : (State.search 177023 234240 147 2).Closed :=
  checkCertificate_sound cert_chunk55 _ (by decide +kernel)

end OddValuation17
