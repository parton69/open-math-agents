import OddValuation17.Core

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk0 : Certificate := (P (P (P D D) (E (P (P (P D D) (E (J 31 D) (E (J 31 D) (E (J 31 D) (E (J 31 D) D))))) D) (E (P (P (P (P D D) D) (E (J 33 D) (E (J 35 D) (E (J 35 D) D)))) D) (E (P (P (P (P D D) D) (E (J 33 D) (E (J 35 D) (E (J 35 D) D)))) D) (E (P (P (P (P D D) D) (E (J 33 D) (E (J 35 D) D))) D) (E (P (P (P D D) (E (J 33 D) D)) D) D)))))) (E (P (P (P (P (P D D) D) (E (J 37 D) (E (J 39 D) (E (J 39 D) (E (J 39 D) D))))) D) (E (J 55 D) (E (J 65 D) (E (J 65 D) (E (J 65 D) (E (J 65 D) D)))))) (E (P (P (P (P (P (P D (E (J 31 D) (E (J 31 D) (E (J 31 D) D)))) D) D) (E (J 41 D) (E (J 45 D) (E (J 45 D) (E (J 45 D) D))))) D) (E (J 67 D) (E (J 81 D) (E (J 83 D) (E (J 83 D) D))))) (E (P (P (P (P (P (P D (E (J 31 D) (E (J 31 D) D))) D) D) (E (J 43 D) (E (J 45 D) (E (J 45 D) D)))) D) (E (J 67 D) (E (J 83 D) (E (J 83 D) D)))) (E (P (P (P (P (P (P D (E (J 31 D) D)) D) D) (E (J 43 D) (E (J 45 D) D))) D) (E (J 67 D) (E (J 83 D) D))) (E (P (P (P (P (P (P D (E (J 31 D) D)) D) D) (E (J 43 D) D)) D) (E (J 67 D) D)) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk0 : (State.search 143 168 17 3).Closed :=
  checkCertificate_sound cert_chunk0 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1 : Certificate := (P (P (P (P D (E (P D D) (E (P D D) (E (P D D) D)))) D) (E (P (P (P (P D D) D) (E (J 37 D) (E (J 39 D) (E (J 39 D) (E (J 39 D) D))))) D) (E (P (P (P (P (P D (E D (E (J 31 D) D))) D) D) (E (J 41 D) (E (J 43 D) (E (J 43 D) D)))) D) (E (P (P (P (P (P D (E D D)) D) D) (E (J 41 D) (E (J 43 D) D))) D) (E (P (P (P (P (P D (E D D)) D) D) (E (J 41 D) D)) D) D))))) (E (P (P (P (P (P (P D (E (J 33 D) (E (J 35 D) (E (J 35 D) D)))) D) D) (E (J 47 D) (E (J 51 D) (E (J 51 D) (E (J 51 D) D))))) D) (E (J 79 D) (E (J 99 D) (E (J 101 D) (E (J 101 D) D))))) (E (P (P (P (P (P (P (P D (E (J 35 D) (E (J 35 D) D))) (E (J 37 D) (E (J 39 D) D))) D) D) (E (J 55 D) (E (J 61 D) (E (J 61 D) D)))) D) (E (J 107 D) (E (J 147 D) (E (J 151 D) D)))) (E (P (P (P (P (P (P (P D (E (J 35 D) D)) (E (J 37 D) (E (J 39 D) D))) D) D) (E (J 55 D) (E (J 61 D) D))) D) (E (J 109 D) (E (J 153 D) D))) (E (P (P (P (P (P (P (P D (E (J 35 D) D)) (E (J 37 D) D)) D) D) (E (J 55 D) D)) D) (E (J 109 D) D)) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1 : (State.search 1859 2196 17 3).Closed :=
  checkCertificate_sound cert_chunk1 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk2 : Certificate := (P (P (P (P D (E (P D D) (E (P D D) (E (P D D) D)))) D) (E (P (P (P (P D D) D) (E (J 37 D) (E (J 39 D) (E (J 39 D) D)))) D) (E (P (P (P (P (P D (E D (E (J 31 D) D))) D) D) (E (J 41 D) (E (J 45 D) D))) D) (E (P (P (P (P (P D (E (J 31 D) D)) D) D) (E (J 41 D) D)) D) D)))) (E (P (P (P (P (P (P (P D (E D (E (P D D) D))) (E (J 33 D) (E (J 35 D) D))) D) D) (E (J 47 D) (E (J 51 D) (E (J 51 D) D)))) D) (E (J 81 D) (E (J 103 D) (E (J 105 D) D)))) (E (P (P (P (P (P (P (P D (E (J 35 D) (E (J 35 D) D))) (E (J 37 D) (E (J 39 D) D))) D) D) (E (J 57 D) (E (J 63 D) D))) D) (E (J 111 D) (E (J 157 D) D))) (E (P (P (P (P (P (P (P D (E (J 35 D) D)) (E (J 37 D) D)) D) D) (E (J 57 D) D)) D) (E (J 113 D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk2 : (State.search 24167 28560 17 3).Closed :=
  checkCertificate_sound cert_chunk2 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk3 : Certificate := (E (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) (E (P (P (P (P D D) D) (E (J 37 D) (E (J 39 D) D))) D) (E (P (P (P (P (P D (E D D)) D) D) (E (J 41 D) D)) D) D))) (E (P (P (P (P (P (P (P D (E D (E (J 33 D) D))) (E (J 33 D) (E (J 35 D) D))) D) D) (E (J 47 D) (E (J 51 D) D))) D) (E (J 81 D) (E (J 105 D) D))) (E (P (P (P (P (P (P (P D (E (J 35 D) D)) (E (J 37 D) D)) D) D) (E (J 57 D) D)) D) (E (J 111 D) D)) D))) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 37 D) D)) D) D)) (E (P (P (P (P (P (P (P D (E D D)) (E (J 33 D) D)) D) D) (E (J 47 D) D)) D) (E (J 81 D) D)) D)) D) (E (P (P D (E (P D (E (J 81 D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk3 : (State.power 11 12 13 4 3).Closed :=
  checkCertificate_sound cert_chunk3 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk4 : Certificate := (P (P (P (P D (E (P D D) (E (P D D) (E (P D D) D)))) D) (E (P (P (P (P (P D (E D (E (J 31 D) (E (J 31 D) D)))) D) D) (E (J 39 D) (E (J 43 D) (E (J 43 D) (E (J 43 D) D))))) D) (E (P (P (P (P (P D (E (J 31 D) (E (J 33 D) D))) D) D) (E (J 43 D) (E (J 47 D) (E (J 47 D) D)))) D) (E (P (P (P (P (P D (E (J 31 D) D)) D) D) (E (J 45 D) (E (J 49 D) D))) D) (E (P (P (P (P (P D (E (J 31 D) D)) D) D) (E (J 45 D) D)) D) D))))) (E (P (P (P (P (P (P (P D (E (J 33 D) (E (J 33 D) (E (J 33 D) D)))) (E (J 35 D) (E (J 37 D) (E (J 37 D) D)))) D) D) (E (J 51 D) (E (J 57 D) (E (J 57 D) (E (J 57 D) D))))) D) (E (J 95 D) (E (J 125 D) (E (J 127 D) (E (J 127 D) D))))) (E (P (P (P (P (P (P (P (P D D) (E (J 37 D) (E (J 39 D) D))) (E (J 39 D) (E (J 41 D) D))) D) D) (E (J 61 D) (E (J 69 D) (E (J 71 D) D)))) D) (E (J 137 D) (E (J 213 D) (E (J 221 D) D)))) (E (P (P (P (P (P (P (P (P D D) (E (J 37 D) D)) (E (J 41 D) (E (J 43 D) D))) D) D) (E (J 63 D) (E (J 71 D) D))) D) (E (J 141 D) (E (J 223 D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 37 D) D)) (E (J 41 D) D)) D) D) (E (J 63 D) D)) D) (E (J 141 D) D)) D)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk4 : (State.search 1573 1862 17 3).Closed :=
  checkCertificate_sound cert_chunk4 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk5 : Certificate := (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P D D) D) (E (P (P D D) D) D)))) D) (E (P (P (P (P (P (P D (E (J 33 D) (E (J 33 D) D))) (E (J 35 D) (E (J 37 D) D))) D) D) (E (J 51 D) (E (J 55 D) (E (J 55 D) D)))) D) (E (P (P (P (P (P (P (P D D) (E (J 35 D) (E (J 37 D) D))) (E (J 39 D) (E (J 41 D) D))) D) D) (E (J 59 D) (E (J 65 D) D))) D) (E (P (P (P (P (P (P (P D D) (E (J 35 D) D)) (E (J 39 D) D)) D) D) (E (J 59 D) D)) D) D)))) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 41 D) (E (J 41 D) D))) (E (J 43 D) (E (J 47 D) D))) D) D) (E (J 71 D) (E (J 83 D) (E (J 83 D) D)))) D) (E (J 197 D) (E (J 407 D) (E (J 431 D) D)))) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 47 D) (E (J 49 D) D))) (E (J 51 D) (E (J 55 D) D))) D) D) (E (J 95 D) (E (J 113 D) D))) D) (E (J 549 D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 47 D) D)) (E (J 53 D) D)) D) D) (E (J 95 D) D)) D) (E (J 613 D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk5 : (State.search 20449 24339 17 3).Closed :=
  checkCertificate_sound cert_chunk5 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk6 : Certificate := (E (P (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P (P D (E (J 33 D) (E (J 33 D) D))) (E (J 35 D) (E (J 37 D) D))) D) D) (E (J 51 D) (E (J 57 D) D))) D) (E (P (P (P (P (P (P (P D D) (E (J 35 D) D)) (E (J 39 D) D)) D) D) (E (J 59 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 41 D) (E (J 43 D) D))) (E (J 45 D) (E (J 47 D) D))) D) D) (E (J 75 D) (E (J 85 D) D))) D) (E (J 213 D) (E (J 491 D) D))) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 47 D) D)) (E (J 53 D) D)) D) D) (E (J 99 D) D)) D) (E (J 713 D) D)) D))) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P (P D (E (J 33 D) D)) (E (J 35 D) D)) D) D) (E (J 51 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 41 D) D)) (E (J 45 D) D)) D) D) (E (J 75 D) D)) D) (E (J 215 D) D)) D)) D) (E (P (P D (E (P D (E (J 215 D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk6 : (State.power 121 133 13 3 3).Closed :=
  checkCertificate_sound cert_chunk6 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk7 : Certificate := (P (P (P (P D (E (P D D) (E (P D D) (E (P D D) D)))) D) (E (P (P (P (P (P D (E D (E (J 31 D) (E (J 31 D) D)))) D) D) (E (J 41 D) (E (J 43 D) (E (J 43 D) D)))) D) (E (P (P (P (P (P D (E (J 33 D) (E (J 33 D) D))) D) D) (E (J 45 D) (E (J 49 D) D))) D) (E (P (P (P (P (P D (E (J 33 D) D)) D) D) (E (J 45 D) D)) D) D)))) (E (P (P (P (P (P (P (P D (E (J 33 D) (E (J 35 D) D))) (E (J 37 D) (E (J 37 D) (E (J 37 D) D)))) D) D) (E (J 53 D) (E (J 59 D) (E (J 59 D) D)))) D) (E (J 101 D) (E (J 137 D) (E (J 141 D) D)))) (E (P (P (P (P (P (P (P (P D D) (E (J 37 D) (E (J 39 D) D))) (E (J 41 D) (E (J 43 D) D))) D) D) (E (J 65 D) (E (J 73 D) D))) D) (E (J 151 D) (E (J 251 D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 37 (P D D)) D)) (E (J 41 D) D)) D) D) (E (J 65 D) D)) D) (E (J 155 D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk7 : (State.search 17303 20496 17 3).Closed :=
  checkCertificate_sound cert_chunk7 _ (by decide +kernel)

end OddValuation17
