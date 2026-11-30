import OddValuation17.Certificate006

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk56 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 57 D) D)) D) D) (E (J 67 D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 61 D) D)) D) D) (E (J 73 D) D)) D) (E (J 85 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 109 D) D)) (E (J 123 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 165 D) D)) D) (E (J 243 D) D)) (E (J 333 D) D)) D) (E (J 2327 D) D))) (E (J 37 (P (P D (E (J 501 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk56 : (State.search 102487 128840 31 3).Closed :=
  checkCertificate_sound cert_chunk56 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk57 : Certificate := (P (P (P (P (S (State.search 102487 128840 31 3) chunk56) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) (E (J 159 D) D)) D) D) (E (J 257 D) D)) D) (E (J 511 D) D)) (E (J 1179 D) D))) (E (J 41 (P D (E (J 1239 D) D))) D))) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 165 D) D)) D) D) D) (E (J 195 D) D)) D) D) (E (J 231 D) D)) D) (E (J 269 D) D)) D) D) (E (J 373 D) D)) (E (J 435 D) D)) D) (E (J 679 D) D)) D) D) (E (J 37619 D) D))) (E (J 67 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk57 : (State.search 102487 128840 23 3).Closed :=
  checkCertificate_sound cert_chunk57 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk58 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (J 67 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 73 D) D)) D) (E (J 85 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 109 D) D)) (E (J 123 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 165 D) D)) D) (E (J 243 D) D)) (E (J 333 D) D)) D) (E (J 2357 D) D))) D)) (E (J 39 (P (P (P (P (P (P (P (P (P (P D (E (J 123 D) D)) D) D) (E (J 159 D) D)) D) D) (E (J 257 D) D)) D) (E (J 513 D) D)) (E (J 1187 D) D))) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk58 : (State.search 1127357 1417248 27 3).Closed :=
  checkCertificate_sound cert_chunk58 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk59 : Certificate := (E (J 15 (P (P (P (P (P (P (P (P (P (P (S (State.search 847 1064 37 3) chunk43) D) D) (S (State.power 847 1064 31 1 2) chunk44)) (S (State.power 847 1064 29 1 2) chunk45)) D) D) (S (State.power 847 1064 23 1 2) chunk46)) D) (E (J 119 (P (P (P (P (P (S (State.search 16093 21280 131 2) chunk47) D) (E (J 2195 D) (E (J 2537 D) D))) D) D) D)) (E (J 175 (S (State.search 305767 405384 177 2) chunk48)) (E (J 179 D) (E (J 179 D) D))))) (E (J 409 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 14399 19152 443 2) chunk51) D) (E (J 6313 D) D)) D) D) (E (J 7881 D) D)) (E (J 8605 D) D)) D) D) D) D) (E (J 16337 D) D)) (E (J 20039 D) D)) D) D) D) D)) D))) (E (J 15 (P (P (P (P (P (P (S (State.search 9317 11712 29 3) chunk53) D) D) (S (State.power 9317 11712 23 1 2) chunk54)) D) (E (J 129 (P (P (P (P (P (P (P (P (S (State.search 177023 234240 147 2) chunk55) D) D) D) (E (J 2237 D) D)) (E (J 2917 D) D)) D) D) (E (J 91595 D) D))) (E (J 199 D) (E (J 205 D) D)))) (E (J 569 D) D))) (E (J 15 (P (P (P (S (State.search 102487 128840 23 3) chunk57) D) (E (J 131 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 829 D) D)) D) D) (E (J 1049 D) D)) (E (J 1157 D) D)) D) D) D) D) (E (J 2597 D) D)) (E (J 3563 D) D)) D) D)) (E (J 201 D) D))) (E (J 591 D) D))) (E (J 15 (P (P (P (P (P (S (State.search 1127357 1417248 27 3) chunk58) D) (E (J 59 (P (P (P D D) D) (E (J 47761 D) D))) D)) D) (E (J 131 D) (E (J 201 D) D))) (E (J 593 D) D))) (E (J 15 (P (P (P (P (P D D) (E (J 59 D) D)) D) (E (J 131 D) D)) (E (J 593 D) D))) (E (J 15 D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk59 : (State.power 7 8 11 2 3).Closed :=
  checkCertificate_sound cert_chunk59 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk60 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 51 D) (E (J 51 D) (E (J 51 D) D)))) (E (J 53 D) (E (J 55 D) (E (J 55 D) D)))) D) (E (J 63 D) (E (J 65 D) (E (J 65 D) D)))) D) D) (E (J 91 D) (E (J 101 D) (E (J 101 D) D)))) (E (J 115 D) (E (J 131 D) (E (J 133 D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 51 D) (E (J 51 D) D))) D) (E (J 55 D) (E (J 57 D) D))) (E (J 59 D) (E (J 61 D) D))) D) (E (J 71 D) (E (J 75 D) D))) D) D) (E (J 111 D) (E (J 123 (P D D)) D))) (E (J 145 D) (E (J 173 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 51 D) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 71 D) D)) D) D) (E (J 111 D) D)) (E (J 147 D) D)) D) D) (E (P (P (P D (E (J 147 D) D)) D) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk60 : (State.power 931 1140 23 1 2).Closed :=
  checkCertificate_sound cert_chunk60 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk61 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E (J 41 D) (E (J 43 D) D))) D) D) (E (P (P (P (P D D) (E (J 43 D) D)) D) D) D))) (E (P (P (P (P (P D D) (E (J 45 D) (E (J 47 D) D))) D) D) (E (J 59 D) (E (J 63 D) D))) (E (P (P (P (P (P (P D (E (J 43 D) D)) D) (E (J 47 D) D)) D) D) (E (J 63 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) (E (J 53 D) D))) D) (E (J 59 D) (E (J 61 D) D))) (E (J 63 D) (E (J 65 D) D))) D) (E (J 75 D) (E (J 79 D) D))) D) D) (E (J 121 D) (E (J 139 D) D))) (E (J 165 D) (E (J 203 D) D))) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 57 D) D)) D) (E (J 65 D) D)) (E (J 71 D) D)) D) (E (J 87 D) D)) D) D) (E (J 155 D) D)) (E (J 235 D) (E (J 321 D) D))) D)) (E (J 25 (P (P (P D (E (J 157 D) D)) (E (J 239 D) D)) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk61 : (State.search 17689 21717 23 3).Closed :=
  checkCertificate_sound cert_chunk61 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk62 : Certificate := (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P (P D (E (J 39 D) (E (J 39 D) D))) D) D) (E (P (P (P D (E (J 39 D) D)) D) D) D)))) (E (P (P (P (P D (E (J 41 D) (E (J 41 D) (E (J 41 D) D)))) D) D) (E (J 51 D) (E (J 53 D) (E (J 53 D) D)))) (E (P (P (P (P (P D D) (E (J 43 D) (E (J 43 D) D))) D) D) (E (J 53 D) (E (J 57 D) D))) (E (P (P (P (P (P D D) (E (J 43 D) D)) D) D) (E (J 55 D) D)) D)))) D) D) (S (State.power 931 1140 23 1 2) chunk60)) D) (E (P (S (State.search 17689 21717 23 3) chunk61) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P (P D D) (E (J 41 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 59 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 75 D) D)) D) D) (E (J 123 D) D)) (E (J 169 D) (E (J 209 D) D))) D) D) (E (J 25 (P (P (P (P D D) (E (J 159 D) D)) (E (J 243 D) D)) D)) D))) D) (E (P (P (P (P (P D (E (P (P D D) (E (J 59 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 123 D) D)) (E (J 169 D) D)) D) D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk62 : (State.power 49 57 19 1 3).Closed :=
  checkCertificate_sound cert_chunk62 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk63 : Certificate := (P (P (P (P D D) D) (E (P (P (P (P (P D (E (J 43 D) (E (J 43 D) (E (J 43 D) D)))) D) (E (J 47 D) (E (J 49 D) (E (J 49 D) D)))) D) D) (E (P (P (P (P (P D (E (J 45 D) (E (J 45 D) D))) D) (E (J 49 D) (E (J 51 D) D))) D) D) (E (P (P (P (P (P D (E (J 45 D) D)) D) (E (J 49 D) D)) D) D) D)))) (E (P (P (P (P (P (P (P D (E (J 45 D) (E (J 45 D) (E (J 45 D) D)))) (E (J 47 D) (E (J 47 D) (E (J 47 D) D)))) D) (E (J 53 D) (E (J 55 D) (E (J 55 D) D)))) D) D) (E (J 73 D) (E (J 79 D) (E (J 79 D) D)))) (E (P (P (P (P (P (P (P D (E (J 47 D) (E (J 47 D) D))) (E (J 49 D) (E (J 51 D) D))) D) (E (J 57 D) (E (J 59 D) D))) D) D) (E (J 79 D) (E (J 87 D) D))) (E (P (P (P (P (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) (E (J 57 D) D)) D) D) (E (J 79 D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk63 : (State.search 833 1026 29 3).Closed :=
  checkCertificate_sound cert_chunk63 _ (by decide +kernel)

end OddValuation17
