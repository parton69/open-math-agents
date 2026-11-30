import OddValuation17.Certificate049

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk400 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 35275 46872 457 2) chunk399) D) D) D) (E (J 825 D) D)) D) D) (E (J 847 D) D)) D) (E (J 861 D) D)) D) D) (E (J 885 D) D)) (E (J 893 D) D)) D) D) D) D) (E (J 939 D) D)) (E (J 949 D) D)) D) D) D) D) (E (J 1005 D) D)) D) D) D) (E (J 1057 D) D)) D) (E (J 1087 D) D)) D) D) D) (E (J 1151 D) D)) D) D) (E (J 1207 D) D)) D) (E (J 1247 D) D)) D) D) (E (J 1317 D) D)) D) D) (E (J 1399 D) D)) D) D) D) (E (J 1527 D) D)) D) D) (E (J 1647 D) D)) D) (E (J 1739 D) D)) (E (J 1791 D) D)) D) D) D) D) (E (J 2113 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk400 : (State.search 35275 46872 337 2).Closed :=
  checkCertificate_sound cert_chunk400 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk401 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 425 558 101 3) chunk395) D) (E (J 193 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 41225 54684 269 2) chunk396) D) D) (E (J 735 D) D)) D) D) (E (J 785 D) D)) D) D) (E (J 847 D) D)) D) D) D) D) (E (J 985 D) D)) (E (J 1019 D) D)) D) D) (E (J 1145 D) D)) D) (E (J 1251 D) D)) (E (J 1315 D) D)) D) (E (J 1467 D) D)) D) D) D) D) D) (E (J 2337 D) D)) D) D) D) D) D) (E (J 6981 D) D)) (E (J 10813 D) D)) D)) (E (J 197 D) D))) D) D) D) (S (State.power 425 558 89 1 2) chunk398)) D) D) (E (J 289 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 35275 46872 337 2) chunk400) D) D) (E (J 2383 D) D)) D) D) D) D) D) D) (E (J 3491 D) D)) D) (E (J 4059 D) D)) (E (J 4427 D) D)) D) (E (J 5433 D) D)) D) D) D) D) D) D) (E (J 34557 D) D)) D)) (E (J 303 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk401 : (State.search 425 558 83 3).Closed :=
  checkCertificate_sound cert_chunk401 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk402 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 841 D) D)) D) D) (E (J 853 D) D)) (E (J 857 D) D)) D) D) (E (J 871 D) D)) D) D) (E (J 883 D) D)) D) D) D) D) (E (J 907 D) D)) D) D) (E (J 923 D) D)) (E (J 927 D) D)) D) D) (E (J 943 D) D)) D) D) (E (J 961 D) D)) D) D) D) D) (E (J 993 D) D)) D) D) (E (J 1013 D) D)) D) D) D) D) D) D) D) D) (E (J 1083 D) D)) (E (J 1091 D) D)) D) D) D) D) D) (E (J 1147 D) D)) D) D) (E (J 1179 D) D)) D) (E (J 1203 D) D)) D) D) D) (E (J 1251 D) D)) D) (E (J 1277 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk402 : (State.search 33575 44640 487 2).Closed :=
  checkCertificate_sound cert_chunk402 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk403 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 33575 44640 487 2) chunk402) D) D) D) (E (J 1337 D) D)) D) D) D) D) D) (E (J 1439 D) D)) D) (E (J 1479 D) D)) (E (J 1499 D) D)) D) (E (J 1543 D) D)) D) D) D) (E (J 1643 D) D)) D) D) (E (J 1727 D) D)) D) (E (J 1791 D) D)) D) D) (E (J 1899 D) D)) (E (J 1937 D) D)) D) D) D) D) (E (J 2169 D) D)) (E (J 2223 D) D)) D) D) D) D) (E (J 2553 D) D)) D) D) D) (E (J 2917 D) D)) D) (E (J 3147 D) D)) D) D) D) (E (J 3757 D) D)) D) D) (E (J 4425 D) D)) D) (E (J 5039 D) D)) D) D) (E (J 6405 D) D)) D) D) (E (J 8895 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk403 : (State.search 33575 44640 367 2).Closed :=
  checkCertificate_sound cert_chunk403 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk404 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 1141 D) D)) (E (J 1227 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 1493 D) D)) (E (J 1643 D) D)) D) D) (E (J 2405 D) D)) D) D) D)) D) (E (J 165 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 1909 D) D)) (E (J 2163 D) D)) D) D) (E (J 3707 D) D)) D) D) (E (J 15811 D) D))) D)) D) D) (E (J 171 (P (P (P (P (P (P (P (P D D) D) D) (E (J 3439 D) D)) (E (J 4359 D) D)) D) D) (E (J 27241 D) D))) D)) D) D) (E (J 179 (P (P (P (P (P D D) D) D) D) (E (J 25443 D) D))) D)) (E (J 181 (P (P (P (P (P D (E (J 4189 D) D)) D) D) D) D)) D)) D) D) D) D) (E (J 199 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk404 : (State.search 7225 9517 139 3).Closed :=
  checkCertificate_sound cert_chunk404 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk405 : Certificate := (E (J 63 (P (P (P (P (P (P (P (P (P (S (State.search 425 558 83 3) chunk401) D) (E (J 351 (P (P (P (P (P (P (P (S (State.search 33575 44640 367 2) chunk403) D) D) D) (E (J 19281 D) D)) D) D) (E (J 215131 D) D))) (E (J 373 D) D))) D) D) (E (J 553 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 5197 D) D)) (E (J 5341 D) D)) D) (E (J 5661 D) D)) D) D) (E (J 6229 D) D)) D) D) (E (J 6937 D) D)) (E (J 7215 D) D)) D) D) (E (J 8215 D) D)) D) D) (E (J 9569 D) D)) D) D) D) D) (E (J 13327 D) D)) D) D) (E (J 17589 D) D)) (E (J 19721 D) D)) D) D) (E (J 31239 D) D)) D) D) (E (J 77445 D) D)) D)) (E (J 615 D) D))) (E (J 699 D) (E (J 811 D) D))) D) (E (J 1673 D) (E (J 2645 D) D))) D)) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 7225 9517 139 3) chunk404) (E (J 203 D) D)) D) D) (E (J 219 D) D)) D) (E (J 231 D) D)) D) D) D) D) D) D) (E (J 297 D) D)) D) (E (J 329 D) D)) (E (J 349 D) D)) D) (E (J 401 D) D)) (E (J 433 D) D)) D) (E (J 527 D) D)) D) D) D) (E (J 1023 D) D)) D) D) (E (J 5763 D) D))) (E (J 83 (P D D)) (E (J 83 D) (E (J 83 D) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk405 : (State.power 25 31 17 1 3).Closed :=
  checkCertificate_sound cert_chunk405 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk406 : Certificate := (E (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 71 D) (E (J 71 D) D))) D) D) (E (P (P (P (P D D) (E (J 73 D) D)) D) D) D))) (E (P (P (P (P (P D D) (E (J 73 D) (E (J 75 D) D))) D) D) (E (J 83 D) (E (J 85 D) D))) (E (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 81 D) D)) D) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 99 D) (E (J 101 D) D))) (E (J 103 D) (E (J 107 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 101 D) D)) (E (J 107 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 73 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E D D)) D) (E (J 77 D) D)) D) D) (E (J 85 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk406 : (State.power 125 156 47 1 3).Closed :=
  checkCertificate_sound cert_chunk406 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk407 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) (E (J 83 D) D))) D) D) (E (P (P (P (P (P D (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 77 (P D (E D D))) D)) (E (J 81 D) D)) D) (E (J 87 D) (E (J 87 D) D))) D) D) (E (J 99 D) (E (J 101 D) D))) (E (P (P (P (P (P (P (P D (E (J 79 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 101 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) (E (J 97 D) D))) D) (E (J 103 D) (E (J 105 D) D))) D) D) (E (J 121 D) (E (J 125 D) D))) (E (J 131 D) (E (J 135 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 127 D) D)) (E (J 137 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk407 : (State.search 5375 6864 53 3).Closed :=
  checkCertificate_sound cert_chunk407 _ (by decide +kernel)

end OddValuation17
