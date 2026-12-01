import OddValuation17.Certificate037

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk304 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 709 D) D)) D) D) (E (J 725 D) D)) D) (E (J 735 D) D)) D) D) (E (J 753 D) D)) (E (J 759 D) D)) D) D) D) D) (E (J 793 D) D)) (E (J 799 D) D)) D) D) D) D) (E (J 839 D) D)) D) D) D) (E (J 875 D) D)) D) (E (J 895 D) D)) D) D) D) (E (J 937 D) D)) D) D) (E (J 975 D) D)) D) (E (J 1001 D) D)) D) D) (E (J 1045 D) D)) D) D) (E (J 1095 D) D)) D) D) D) (E (J 1173 D) D)) D) D) (E (J 1243 D) D)) D) (E (J 1295 D) D)) (E (J 1323 D) D)) D) D) D) D) (E (J 1491 D) D)) D) D) (E (J 1621 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk304 : (State.search 84095 111720 331 2).Closed :=
  checkCertificate_sound cert_chunk304 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk305 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 767 D) D)) D) D) (E (J 785 D) D)) D) (E (J 797 D) D)) D) D) (E (J 817 D) D)) (E (J 825 D) D)) D) D) D) D) (E (J 865 D) D)) (E (J 873 D) D)) D) D) D) D) (E (J 919 D) D)) D) D) D) (E (J 963 D) D)) D) (E (J 987 D) D)) D) D) D) (E (J 1039 D) D)) D) D) (E (J 1085 D) D)) D) (E (J 1117 D) D)) D) D) (E (J 1173 D) D)) D) D) (E (J 1237 D) D)) D) D) D) (E (J 1337 D) D)) D) D) (E (J 1427 D) D)) D) (E (J 1497 D) D)) (E (J 1535 D) D)) D) D) D) D) (E (J 1765 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk305 : (State.search 82885 110124 333 2).Closed :=
  checkCertificate_sound cert_chunk305 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk306 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 989 D) D)) D) D) D) (E (J 1027 D) D)) D) D) (E (J 1061 D) D)) D) (E (J 1085 D) D)) D) D) (E (J 1123 D) D)) (E (J 1137 D) D)) D) D) D) D) (E (J 1211 D) D)) (E (J 1229 D) D)) D) D) D) D) (E (J 1323 D) D)) D) D) D) (E (J 1415 D) D)) D) (E (J 1467 D) D)) D) D) D) (E (J 1587 D) D)) D) D) (E (J 1695 D) D)) D) (E (J 1777 D) D)) D) D) (E (J 1923 D) D)) D) D) (E (J 2099 D) D)) D) D) D) (E (J 2405 D) D)) D) D) (E (J 2713 D) D)) D) (E (J 2975 D) D)) (E (J 3129 D) D)) D) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk306 : (State.search 79255 105336 341 2).Closed :=
  checkCertificate_sound cert_chunk306 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk307 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 605 798 149 3) chunk303) D) D) D) D) (E (J 273 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 84095 111720 331 2) chunk304) D) D) D) D) D) D) (E (J 2067 D) D)) D) (E (J 2253 D) D)) (E (J 2363 D) D)) D) (E (J 2621 D) D)) D) D) D) D) D) D) (E (J 4419 D) D)) D) D) D) D) (E (J 9423 D) D)) (E (J 12337 D) D)) D) (E (J 33507 D) D)) D)) D)) (E (J 281 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 82885 110124 333 2) chunk305) (E (J 1951 D) D)) D) D) D) D) D) D) (E (J 2635 D) D)) D) (E (J 2945 D) D)) (E (J 3135 D) D)) D) (E (J 3607 D) D)) D) D) D) D) D) D) (E (J 8195 D) D)) D) D) D) D) (E (J 543203 D) D))) D)) D) D) (E (J 311 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 79255 105336 341 2) chunk306) D) (E (J 4267 D) D)) D) D) (E (J 5533 D) D)) D) D) D) D) D) D) (E (J 20949 D) D)) D) (E (J 132519 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk307 : (State.search 605 798 131 3).Closed :=
  checkCertificate_sound cert_chunk307 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk308 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 1247 D) D)) (E (J 1263 D) D)) D) (E (J 1293 D) D)) D) D) D) (E (J 1361 D) D)) D) D) (E (J 1421 D) D)) D) (E (J 1463 D) D)) D) D) (E (J 1533 D) D)) (E (J 1559 D) D)) D) D) D) D) (E (J 1705 D) D)) (E (J 1739 D) D)) D) D) D) D) (E (J 1935 D) D)) D) D) D) (E (J 2135 D) D)) D) (E (J 2257 D) D)) D) D) D) (E (J 2555 D) D)) D) D) (E (J 2847 D) D)) D) (E (J 3089 D) D)) D) D) (E (J 3553 D) D)) D) D) (E (J 4207 D) D)) D) D) D) (E (J 5645 D) D)) D) D) (E (J 7697 D) D)) D) (E (J 10253 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk308 : (State.search 76835 102144 349 2).Closed :=
  checkCertificate_sound cert_chunk308 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk309 : Certificate := (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 605 798 131 3) chunk307) D) (E (J 337 (P (P (P (P (P (S (State.search 76835 102144 349 2) chunk308) (E (J 12335 D) D)) D) D) D) D)) D)) D) D) D) D) D) D) (E (J 501 D) D)) D) (E (J 597 D) D)) (E (J 665 D) D)) D) (E (J 875 D) (E (J 953 D) D))) (E (J 1051 D) (E (J 1171 D) D))) D) (E (J 1831 D) (E (J 2269 D) D))) D) D)) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 215 D) D)) (E (J 219 D) D)) D) D) (E (J 229 D) D)) D) D) (E (J 239 D) D)) D) (E (J 249 D) D)) D) D) (E (J 263 D) D)) D) D) (E (J 283 D) D)) (E (J 291 D) D)) D) D) D) D) (E (J 337 D) D)) (E (J 349 D) D)) D) D) (E (J 397 D) D)) D) (E (J 437 D) D)) D) D) D) D) D) D) (E (J 763 D) D)) D) (E (J 1013 D) D)) (E (J 1223 D) D)) D) (E (J 2187 D) D)) (E (J 3753 D) D)) D)) (E (J 97 D) (E (J 97 D) (E (J 97 D) (E (J 97 D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk309 : (State.power 5 6 11 2 3).Closed :=
  checkCertificate_sound cert_chunk309 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk310 : Certificate := (E (P (P (P (P (P (P (P (P D (E D (E (P D (E D D)) D))) D) D) (E (P (P (P (P (P D D) (E (J 67 D) (E (J 69 D) D))) (E (J 71 D) (E (J 71 D) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 69 D) D)) (E (J 73 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) (E (J 73 D) D))) D) D) (E (J 81 D) (E (J 83 D) D))) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 101 D) (E (J 105 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 105 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P D (E (P D (E (J 63 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk310 : (State.power 25 31 43 1 3).Closed :=
  checkCertificate_sound cert_chunk310 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk311 : Certificate := (P (P (P (P (P (P (P D (E (P D (E (J 65 D) (E (J 65 D) D))) (E (P (P D D) (E (J 65 D) D)) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 73 D) (E (J 75 D) D))) (E (J 77 D) (E (J 79 D) D))) D) D) (E (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 79 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) (E (J 75 D) D))) D) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) (E (J 93 D) (E (J 97 D) D))) D) D) (E (J 115 D) (E (J 119 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) D) (E (J 121 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk311 : (State.search 1025 1302 47 3).Closed :=
  checkCertificate_sound cert_chunk311 _ (by decide +kernel)

end OddValuation17
